"""
=====================================================================
  BROWSER HISTORY MANAGEMENT SYSTEM  -  a Data Structures project
=====================================================================

A small, fully working "web browser" that runs offline on a built-in
fictional web. Its real purpose is to show how classic data structures
solve real problems:

  Data structure         Where it is used                      Cost
  ---------------------  ------------------------------------  ---------
  Doubly Linked List     Back / Forward history of each tab    O(1) move
  Stack (LIFO)           "Reopen closed tab" (last closed,     O(1) push/
                         first restored)                       pop
  Hash Map (dict)        URL -> visit statistics, bookmarks    O(1) avg
  Trie (prefix tree)     Address-bar autocomplete + history    O(k) for a
                         search                                prefix of k
  Min/Max Heap (heapq)   "Most Visited" ranking                O(n log k)
  Queue (deque)          Bounded operation log                 O(1)

How to run:   python browser_history_manager.py
Needs:        Python 3.8+ with Tkinter (included with most installs)
"""

import heapq
import json
import os
import re
import tkinter as tk
from collections import deque
from dataclasses import dataclass, field
from datetime import datetime
from tkinter import filedialog, messagebox, ttk
from typing import Deque, Dict, List, Optional, Tuple

SAVE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "browser_history.json")
TIME_FORMAT = "%Y-%m-%d %H:%M:%S"


# =====================================================================
#  PART 1 - THE DATA STRUCTURES
# =====================================================================

# ---------------------------------------------------------------------
#  1. Doubly Linked List  ->  one per browser tab
# ---------------------------------------------------------------------
class HistoryNode:
    """One visited page. Knows the page before it and the page after it."""

    __slots__ = ("url", "title", "time", "prev", "next")

    def __init__(self, url: str, title: str):
        self.url = url
        self.title = title
        self.time = datetime.now()
        self.prev: Optional["HistoryNode"] = None
        self.next: Optional["HistoryNode"] = None


class TabHistory:
    """
    The history of ONE tab, stored as a doubly linked list.

        HEAD <-> page A <-> page B <-> [page C] <-> page D <-> TAIL
                                         ^ current

    * back()    moves `current` one step left   -> O(1)
    * forward() moves `current` one step right  -> O(1)
    * visit()   adds a new page after `current` and throws away
                everything that was "forward" (exactly like a real browser).
    """

    def __init__(self):
        self.head: Optional[HistoryNode] = None
        self.tail: Optional[HistoryNode] = None
        self.current: Optional[HistoryNode] = None
        self.size = 0

    def visit(self, url: str, title: str) -> int:
        """Add a page. Returns how many 'forward' pages were discarded."""
        node = HistoryNode(url, title)
        if self.current is None:  # empty list
            self.head = self.tail = self.current = node
            self.size = 1
            return 0

        discarded = 0
        walker = self.current.next
        while walker is not None:  # count what we are about to drop
            discarded += 1
            walker = walker.next

        self.current.next = None  # cut the forward branch
        node.prev = self.current
        self.current.next = node
        self.tail = node
        self.current = node
        self.size += 1 - discarded
        return discarded

    def can_back(self) -> bool:
        return self.current is not None and self.current.prev is not None

    def can_forward(self) -> bool:
        return self.current is not None and self.current.next is not None

    def back(self) -> Optional[HistoryNode]:
        if self.can_back():
            self.current = self.current.prev
            return self.current
        return None

    def forward(self) -> Optional[HistoryNode]:
        if self.can_forward():
            self.current = self.current.next
            return self.current
        return None

    def nodes(self) -> List[HistoryNode]:
        """Walk the list head -> tail (used for drawing)."""
        result, walker = [], self.head
        while walker is not None:
            result.append(walker)
            walker = walker.next
        return result

    def position(self) -> Tuple[int, int]:
        """(steps available going back, steps available going forward)."""
        back_steps, walker = 0, self.current
        while walker is not None and walker.prev is not None:
            back_steps += 1
            walker = walker.prev
        forward_steps = self.size - 1 - back_steps if self.size else 0
        return back_steps, forward_steps


# ---------------------------------------------------------------------
#  2. Stack  ->  recently closed tabs
# ---------------------------------------------------------------------
class ClosedTabStack:
    """
    LIFO stack. The tab you closed LAST is the one you get back FIRST.
    Has a maximum size; when full, the oldest closed tab is forgotten.
    """

    def __init__(self, max_size: int = 10):
        self._items: List["Tab"] = []
        self.max_size = max_size

    def push(self, tab: "Tab") -> None:
        if len(self._items) == self.max_size:
            self._items.pop(0)  # drop the oldest (bottom)
        self._items.append(tab)

    def pop(self) -> Optional["Tab"]:
        return self._items.pop() if self._items else None

    def peek(self) -> Optional["Tab"]:
        return self._items[-1] if self._items else None

    def items(self) -> List["Tab"]:
        return list(self._items)  # bottom -> top

    def __len__(self) -> int:
        return len(self._items)


# ---------------------------------------------------------------------
#  3. Trie  ->  autocomplete and history search
# ---------------------------------------------------------------------
class TrieNode:
    __slots__ = ("children", "urls")

    def __init__(self):
        self.children: Dict[str, "TrieNode"] = {}
        self.urls: List[str] = []  # pages whose key ends exactly here


class Trie:
    """
    A prefix tree. Every page is stored under several keys (its URL and
    every word of its title). Looking up a prefix of length k costs O(k)
    to reach the right branch, no matter how many pages are stored.
    """

    def __init__(self):
        self.root = TrieNode()
        self.node_count = 1

    @staticmethod
    def keys_for(url: str, title: str) -> set:
        words = set(re.findall(r"[a-z0-9]+", title.lower()))
        words |= set(re.findall(r"[a-z0-9]+", url.lower()))
        words.add(url.lower())
        return words

    def insert(self, key: str, url: str) -> None:
        node = self.root
        for ch in key:
            if ch not in node.children:
                node.children[ch] = TrieNode()
                self.node_count += 1
            node = node.children[ch]
        if url not in node.urls:
            node.urls.append(url)

    def index_page(self, url: str, title: str) -> None:
        for key in self.keys_for(url, title):
            self.insert(key, url)

    def search_prefix(self, prefix: str, limit: int = 8) -> List[str]:
        """All distinct URLs that have a key starting with `prefix`."""
        prefix = prefix.lower()
        node = self.root
        for ch in prefix:
            node = node.children.get(ch)
            if node is None:
                return []

        found: List[str] = []
        stack = [node]  # iterative depth-first walk of the sub-tree
        while stack and len(found) < limit:
            current = stack.pop()
            for url in current.urls:
                if url not in found:
                    found.append(url)
            for ch in sorted(current.children, reverse=True):
                stack.append(current.children[ch])
        return found[:limit]


# =====================================================================
#  PART 2 - THE FICTIONAL WEB (so everything works offline)
# =====================================================================
@dataclass
class Page:
    title: str
    body: str
    links: List[Tuple[str, str]] = field(default_factory=list)


HOME = "startpage.web"

FICTIONAL_WEB: Dict[str, Page] = {
    HOME: Page(
        "Start Page - The Fictional Web",
        "Welcome! Every site you can visit here is made up, so the browser works "
        "without internet. Click the links below, or type something in the address "
        "bar (try 'python', 'news' or 'games'). Anything with spaces or without a dot "
        "is treated as a search.",
        [("Nimbus Daily News", "nimbus.news"), ("OrbitCart Shopping", "orbitcart.shop"),
         ("LearnLoop Academy", "learnloop.edu"), ("Cosmos Cafe Recipes", "cosmoscafe.food"),
         ("PixelPlay Games", "pixelplay.games"), ("TuneTrail Music", "tunetrail.music"),
         ("WanderWise Travel", "wanderwise.travel")],
    ),
    "nimbus.news": Page(
        "Nimbus Daily News",
        "Top story: The city of Brightport has opened the world's first floating library. "
        "Readers can borrow books by rowing out to it in tiny paper boats.",
        [("Weather report", "nimbus.news/weather"), ("Sports desk", "nimbus.news/sports"),
         ("Back to Start Page", HOME)],
    ),
    "nimbus.news/weather": Page(
        "Nimbus Weather Report",
        "Tomorrow: sunny with a 20% chance of gentle marshmallow clouds. "
        "Wind: 12 km/h from the north-west. Umbrella not required.",
        [("Nimbus Daily News", "nimbus.news"), ("Sports desk", "nimbus.news/sports")],
    ),
    "nimbus.news/sports": Page(
        "Nimbus Sports Desk",
        "The Brightport Otters beat the Harbor Hawks 3-2 in last night's thrilling "
        "chess-boxing final. Fans say it was the best match in a decade.",
        [("Nimbus Daily News", "nimbus.news"), ("Weather report", "nimbus.news/weather")],
    ),
    "orbitcart.shop": Page(
        "OrbitCart - Shop the Galaxy",
        "Deals of the day: solar-powered umbrellas, self-folding socks and a pocket-sized "
        "planetarium. Free shipping to every moon of Jupiter.",
        [("Gadgets aisle", "orbitcart.shop/gadgets"), ("Back to Start Page", HOME)],
    ),
    "orbitcart.shop/gadgets": Page(
        "OrbitCart Gadgets Aisle",
        "Featured gadget: the QuietKeys mechanical keyboard. It types so softly "
        "that even librarians approve of it.",
        [("OrbitCart home", "orbitcart.shop"), ("Learn Python", "learnloop.edu/python")],
    ),
    "learnloop.edu": Page(
        "LearnLoop Academy",
        "Free courses in programming, algorithms and the art of debugging at 2 a.m. "
        "Over 40,000 fictional students enrolled.",
        [("Python for Beginners", "learnloop.edu/python"),
         ("Algorithms Made Easy", "learnloop.edu/algorithms"), ("Back to Start Page", HOME)],
    ),
    "learnloop.edu/python": Page(
        "Python for Beginners - LearnLoop",
        "Lesson 1: variables are like labelled boxes. Lesson 2: loops are like washing "
        "machines, they repeat until the clothes are clean.",
        [("Algorithms Made Easy", "learnloop.edu/algorithms"), ("LearnLoop home", "learnloop.edu")],
    ),
    "learnloop.edu/algorithms": Page(
        "Algorithms Made Easy - LearnLoop",
        "Today's topic: binary search. Guess a number between 1 and 100 in at most "
        "seven tries by always splitting the range in half.",
        [("Python for Beginners", "learnloop.edu/python"), ("LearnLoop home", "learnloop.edu")],
    ),
    "cosmoscafe.food": Page(
        "Cosmos Cafe - Recipes from Everywhere",
        "Our chefs cook with ingredients from seven imaginary countries. "
        "This week's special: cinnamon-cloud pancakes.",
        [("Cinnamon-cloud pancakes", "cosmoscafe.food/pancakes"), ("Back to Start Page", HOME)],
    ),
    "cosmoscafe.food/pancakes": Page(
        "Cinnamon-Cloud Pancakes Recipe",
        "Mix flour, milk, one egg and a pinch of cinnamon. Fry on a medium pan until "
        "golden, then stack them as high as your courage allows.",
        [("Cosmos Cafe home", "cosmoscafe.food"), ("Travel to Lisbon", "wanderwise.travel/lisbon")],
    ),
    "pixelplay.games": Page(
        "PixelPlay - Free Browser Games",
        "Play Dragon Sudoku, Tiny Tractor Racing and the legendary Snail Marathon. "
        "No downloads, no ads, just pixels.",
        [("Back to Start Page", HOME), ("TuneTrail Music", "tunetrail.music")],
    ),
    "tunetrail.music": Page(
        "TuneTrail - Music for Every Mood",
        "Now playing: 'Lo-fi Beats for Debugging'. Playlists include Rainy Monday, "
        "Victory Dance and Quiet Coffee.",
        [("PixelPlay Games", "pixelplay.games"), ("Back to Start Page", HOME)],
    ),
    "wanderwise.travel": Page(
        "WanderWise Travel Guides",
        "Plan your next adventure with honest guides written by people who actually "
        "got lost there.",
        [("Lisbon city guide", "wanderwise.travel/lisbon"), ("Kyoto city guide", "wanderwise.travel/kyoto"),
         ("Back to Start Page", HOME)],
    ),
    "wanderwise.travel/lisbon": Page(
        "Lisbon City Guide - WanderWise",
        "Ride the yellow tram, eat a warm custard tart and climb every hill "
        "at least twice. Best season: spring.",
        [("WanderWise home", "wanderwise.travel"), ("Kyoto city guide", "wanderwise.travel/kyoto")],
    ),
    "wanderwise.travel/kyoto": Page(
        "Kyoto City Guide - WanderWise",
        "Visit the temples at sunrise before the crowds arrive, and always carry "
        "a small notebook for tea-house recommendations.",
        [("WanderWise home", "wanderwise.travel"), ("Lisbon city guide", "wanderwise.travel/lisbon")],
    ),
}


# =====================================================================
#  PART 3 - THE BROWSER ENGINE (all logic, no GUI code)
# =====================================================================
@dataclass
class PageStats:
    """Value stored in the hash map: one entry per unique URL."""
    title: str
    visits: int
    last_visit: datetime


class Tab:
    def __init__(self, tab_id: int):
        self.id = tab_id
        self.history = TabHistory()

    def title(self) -> str:
        node = self.history.current
        return node.title if node else "New Tab"

    def url(self) -> str:
        node = self.history.current
        return node.url if node else ""


class BrowserEngine:
    def __init__(self):
        self.tabs: Dict[int, Tab] = {}           # hash map: tab id -> Tab
        self.order: List[int] = []               # left-to-right tab order
        self.active_id: int = 0
        self._next_id = 1
        self.closed = ClosedTabStack(10)         # stack
        self.stats: Dict[str, PageStats] = {}    # hash map: url -> stats
        self.bookmarks: Dict[str, str] = {}      # hash map: url -> title
        self.history_trie = Trie()               # trie over visited pages
        self.site_index = Trie()                 # trie over the whole fictional web
        self.log: Deque[str] = deque(maxlen=60)  # bounded queue

        for url, page in FICTIONAL_WEB.items():
            self.site_index.index_page(url, page.title)
        self.new_tab()

    # ------------------------------------------------------ helpers
    @property
    def active_tab(self) -> Tab:
        return self.tabs[self.active_id]

    def _log(self, message: str) -> None:
        self.log.appendleft(f"[{datetime.now().strftime('%H:%M:%S')}] {message}")

    @staticmethod
    def normalize(raw: str) -> str:
        text = raw.strip().lower()
        for prefix in ("https://", "http://"):
            if text.startswith(prefix):
                text = text[len(prefix):]
        if text.startswith("www."):
            text = text[4:]
        return text.rstrip("/")

    @staticmethod
    def looks_like_search(raw: str) -> bool:
        text = raw.strip()
        return " " in text or "." not in text

    # ------------------------------------------------------ pages
    def is_real_page(self, url: str) -> bool:
        return url in FICTIONAL_WEB or url.startswith("search:")

    def get_page(self, url: str) -> Page:
        if url.startswith("search:"):
            return self._search_page(url[len("search:"):])
        page = FICTIONAL_WEB.get(url)
        if page:
            return page
        return Page(
            "404 - Page Not Found",
            f"There is no page called '{url}' on the Fictional Web. "
            "Check the spelling or head back to the start page.",
            [("Go to Start Page", HOME)],
        )

    def _search_page(self, query: str) -> Page:
        matches = None
        for word in query.split():
            found = set(self.site_index.search_prefix(word, limit=1000))
            matches = found if matches is None else matches & found
        links = [(FICTIONAL_WEB[u].title, u) for u in sorted(matches or []) if u in FICTIONAL_WEB]
        body = (f"{len(links)} result(s) for '{query}'. (Found using a Trie prefix search.)"
                if links else f"No results for '{query}'. Try a shorter word such as 'news'.")
        return Page(f"Search: {query}", body, links or [("Go to Start Page", HOME)])

    def current_page(self) -> Tuple[Page, str, bool]:
        """(page, url, is_blank_tab)"""
        node = self.active_tab.history.current
        if node is None:
            return FICTIONAL_WEB[HOME], "", True
        return self.get_page(node.url), node.url, False

    # ------------------------------------------------------ tabs
    def new_tab(self) -> Tab:
        tab = Tab(self._next_id)
        self._next_id += 1
        self.tabs[tab.id] = tab
        self.order.append(tab.id)
        self.active_id = tab.id
        self._log(f"New tab #{tab.id} opened -> empty linked list created")
        return tab

    def switch_tab(self, tab_id: int) -> None:
        if tab_id in self.tabs:
            self.active_id = tab_id

    def close_tab(self, tab_id: int) -> None:
        if tab_id not in self.tabs:
            return
        tab = self.tabs.pop(tab_id)
        index = self.order.index(tab_id)
        self.order.remove(tab_id)
        if tab.history.size > 0:
            self.closed.push(tab)
            self._log(f"Closed tab #{tab_id} -> PUSHED onto the stack (size {len(self.closed)})")
        else:
            self._log(f"Closed blank tab #{tab_id} (nothing to remember)")
        if not self.order:
            self.new_tab()
        elif self.active_id == tab_id:
            self.active_id = self.order[min(index, len(self.order) - 1)]

    def reopen_closed_tab(self) -> bool:
        tab = self.closed.pop()
        if tab is None:
            return False
        tab.id = self._next_id
        self._next_id += 1
        self.tabs[tab.id] = tab
        self.order.append(tab.id)
        self.active_id = tab.id
        self._log(f"Reopened '{tab.title()}' -> POPPED from stack (size {len(self.closed)})")
        return True

    # ------------------------------------------------------ navigation
    def navigate(self, raw: str, tab: Optional[Tab] = None) -> None:
        raw = raw.strip()
        if not raw:
            return
        tab = tab or self.active_tab
        if self.looks_like_search(raw):
            url = "search:" + " ".join(raw.lower().split())
        else:
            url = self.normalize(raw)

        if tab.url() == url:
            self._log(f"Reload '{url}' (list unchanged)")
            return

        page = self.get_page(url)
        dropped = tab.history.visit(url, page.title)
        if self.is_real_page(url):
            self._record_visit(url, page.title)
        extra = f", dropped {dropped} forward page(s)" if dropped else ""
        self._log(f"Visit '{url}' -> appended to tail, O(1){extra}")

    def back(self) -> bool:
        node = self.active_tab.history.back()
        if node:
            self._log(f"Back to '{node.url}' -> moved pointer to prev, O(1)")
        return node is not None

    def forward(self) -> bool:
        node = self.active_tab.history.forward()
        if node:
            self._log(f"Forward to '{node.url}' -> moved pointer to next, O(1)")
        return node is not None

    # ------------------------------------------------------ history (hash map + trie)
    def _record_visit(self, url: str, title: str) -> None:
        entry = self.stats.get(url)
        if entry is None:
            self.stats[url] = PageStats(title, 1, datetime.now())
            self.history_trie.index_page(url, title)
        else:
            entry.visits += 1
            entry.title = title
            entry.last_visit = datetime.now()

    def suggest(self, text: str, limit: int = 6) -> List[Tuple[str, str]]:
        """Autocomplete from the history trie -> [(url, title)]."""
        prefix = self.normalize(text)
        if not prefix:
            return []
        urls = self.history_trie.search_prefix(prefix, limit)
        return [(u, self.stats[u].title) for u in urls if u in self.stats]

    def search_history(self, query: str) -> List[str]:
        words = query.lower().split()
        if not words:
            return list(self.stats)
        matches = None
        for word in words:
            found = set(self.history_trie.search_prefix(word, limit=100000))
            matches = found if matches is None else matches & found
        return [u for u in self.stats if u in (matches or set())]

    def sorted_history(self, query: str, mode: str) -> List[Tuple[str, PageStats]]:
        items = [(u, self.stats[u]) for u in self.search_history(query)]
        if mode == "Oldest first":
            items.sort(key=lambda kv: kv[1].last_visit)
        elif mode == "Title (A-Z)":
            items.sort(key=lambda kv: kv[1].title.lower())
        elif mode == "Most visited":
            items.sort(key=lambda kv: (-kv[1].visits, kv[1].title.lower()))
        else:  # Newest first
            items.sort(key=lambda kv: kv[1].last_visit, reverse=True)
        return items

    def top_visited(self, n: int) -> List[Tuple[str, PageStats]]:
        """Heap-based top-n: O(total * log n)."""
        return heapq.nlargest(n, self.stats.items(),
                              key=lambda kv: (kv[1].visits, kv[1].last_visit))

    def delete_page(self, url: str) -> None:
        if self.stats.pop(url, None) is not None:
            self._rebuild_trie()
            self._log(f"Deleted '{url}' from hash map, trie rebuilt")

    def clear_history(self) -> None:
        self.stats.clear()
        self._rebuild_trie()
        self._log("History cleared (hash map emptied, trie reset)")

    def _rebuild_trie(self) -> None:
        self.history_trie = Trie()
        for url, entry in self.stats.items():
            self.history_trie.index_page(url, entry.title)

    # ------------------------------------------------------ bookmarks (hash map)
    def is_bookmarked(self, url: str) -> bool:
        return url in self.bookmarks

    def toggle_bookmark(self, url: str, title: str) -> bool:
        if not url:
            return False
        if url in self.bookmarks:
            del self.bookmarks[url]
            self._log(f"Bookmark removed: '{url}'")
            return False
        self.bookmarks[url] = title
        self._log(f"Bookmark added: '{url}'")
        return True

    # ------------------------------------------------------ saving / loading
    def save(self, path: str) -> None:
        data = {
            "pages": [{"url": u, "title": s.title, "visits": s.visits,
                       "last_visit": s.last_visit.strftime(TIME_FORMAT)}
                      for u, s in self.stats.items()],
            "bookmarks": self.bookmarks,
        }
        with open(path, "w", encoding="utf-8") as handle:
            json.dump(data, handle, indent=2)

    def load(self, path: str) -> bool:
        try:
            with open(path, "r", encoding="utf-8") as handle:
                data = json.load(handle)
            for p in data.get("pages", []):
                self.stats[p["url"]] = PageStats(
                    p["title"], int(p["visits"]),
                    datetime.strptime(p["last_visit"], TIME_FORMAT))
            self.bookmarks = dict(data.get("bookmarks", {}))
            self._rebuild_trie()
            self._log(f"Loaded {len(self.stats)} saved pages")
            return True
        except (OSError, ValueError, KeyError, TypeError):
            return False


# =====================================================================
#  PART 4 - THE GRAPHICAL INTERFACE
# =====================================================================
BG = "#f2f4f9"
ACCENT = "#2f5fd0"
TAB_ACTIVE = "#ffffff"
TAB_IDLE = "#d6dcea"
MUTED = "#6b7388"


def clip(text: str, n: int) -> str:
    return text if len(text) <= n else text[: n - 1] + "..."


class BrowserApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Browser History Management System")
        self.geometry("1120x760")
        self.minsize(900, 640)
        self.configure(bg=BG)

        self.engine = BrowserEngine()
        self.engine.load(SAVE_FILE)
        self._suggest_urls: List[str] = []

        self._setup_style()
        self._build_ui()
        self._bind_shortcuts()
        self.refresh_all()
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    # ------------------------------------------------------ setup
    def _setup_style(self):
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TFrame", background=BG)
        style.configure("TLabel", background=BG)
        style.configure("TLabelframe", background=BG)
        style.configure("TLabelframe.Label", background=BG, foreground=ACCENT,
                        font=("Segoe UI", 10, "bold"))
        style.configure("TNotebook", background=BG)
        style.configure("TNotebook.Tab", padding=(16, 8), font=("Segoe UI", 10, "bold"))
        style.configure("TButton", padding=(10, 5))
        style.configure("Treeview", rowheight=26)
        style.configure("Treeview.Heading", font=("Segoe UI", 10, "bold"))

    def _build_ui(self):
        self.main_nb = ttk.Notebook(self)
        self.main_nb.pack(fill="both", expand=True, padx=8, pady=8)

        self.browser_tab = ttk.Frame(self.main_nb)
        self.history_tab = ttk.Frame(self.main_nb)
        self.top_tab = ttk.Frame(self.main_nb)
        self.bookmark_tab = ttk.Frame(self.main_nb)
        self.ds_tab = ttk.Frame(self.main_nb)

        self.main_nb.add(self.browser_tab, text="Browser")
        self.main_nb.add(self.history_tab, text="History")
        self.main_nb.add(self.top_tab, text="Most Visited")
        self.main_nb.add(self.bookmark_tab, text="Bookmarks")
        self.main_nb.add(self.ds_tab, text="Data Structures")

        self._build_browser_tab()
        self._build_history_tab()
        self._build_top_tab()
        self._build_bookmark_tab()
        self._build_ds_tab()

        self.main_nb.bind("<<NotebookTabChanged>>", lambda e: self.refresh_all())

    def _bind_shortcuts(self):
        self.bind("<Control-t>", lambda e: self.new_tab())
        self.bind("<Control-w>", lambda e: self.close_tab(self.engine.active_id))
        self.bind("<Control-T>", lambda e: self.reopen_tab())
        self.bind("<Alt-Left>", lambda e: self.go_back())
        self.bind("<Alt-Right>", lambda e: self.go_forward())
        self.bind("<Control-l>", lambda e: (self.address.focus_set(), self.address.select_range(0, "end")))

    # ---------------------------------------------------- Browser tab
    def _build_browser_tab(self):
        f = self.browser_tab

        # tab strip
        self.tabstrip = tk.Frame(f, bg=BG)
        self.tabstrip.pack(fill="x", padx=10, pady=(10, 0))

        # navigation bar
        nav = ttk.Frame(f)
        nav.pack(fill="x", padx=10, pady=8)
        self.back_btn = ttk.Button(nav, text="< Back", width=8, command=self.go_back)
        self.fwd_btn = ttk.Button(nav, text="Forward >", width=10, command=self.go_forward)
        self.reload_btn = ttk.Button(nav, text="Reload", width=8, command=self.reload)
        self.home_btn = ttk.Button(nav, text="Home", width=7, command=lambda: self.go(HOME))
        for b in (self.back_btn, self.fwd_btn, self.reload_btn, self.home_btn):
            b.pack(side="left", padx=2)

        self.address_var = tk.StringVar()
        self.address = ttk.Entry(nav, textvariable=self.address_var, font=("Segoe UI", 11))
        self.address.pack(side="left", fill="x", expand=True, padx=8, ipady=3)
        self.address.bind("<Return>", lambda e: self.go(self.address_var.get()))
        self.address.bind("<KeyRelease>", self.on_address_typing)
        self.address.bind("<Escape>", lambda e: self.hide_suggestions())

        ttk.Button(nav, text="Go", width=6, command=lambda: self.go(self.address_var.get())).pack(side="left", padx=2)
        self.star_btn = ttk.Button(nav, text="Bookmark", width=14, command=self.toggle_bookmark)
        self.star_btn.pack(side="left", padx=2)

        # page area
        self.page_container = ttk.Frame(f)
        self.page_container.pack(fill="both", expand=True, padx=10, pady=(0, 6))

        self.page_text = tk.Text(self.page_container, wrap="word", bg="white", relief="flat",
                                 padx=28, pady=22, font=("Segoe UI", 11), cursor="arrow",
                                 highlightthickness=1, highlightbackground="#c8cedd")
        scroll = ttk.Scrollbar(self.page_container, command=self.page_text.yview)
        self.page_text.configure(yscrollcommand=scroll.set, state="disabled")
        scroll.pack(side="right", fill="y")
        self.page_text.pack(side="left", fill="both", expand=True)

        self.page_text.tag_configure("h1", font=("Segoe UI", 20, "bold"), foreground="#1b2540", spacing3=10)
        self.page_text.tag_configure("body", font=("Segoe UI", 12), spacing3=8, lmargin1=0)
        self.page_text.tag_configure("h2", font=("Segoe UI", 13, "bold"), foreground=ACCENT, spacing1=10, spacing3=4)
        self.page_text.tag_configure("link", foreground=ACCENT, underline=True, font=("Segoe UI", 12))
        self.page_text.tag_configure("url", foreground=MUTED, font=("Segoe UI", 9))
        self.page_text.tag_configure("note", foreground=MUTED, font=("Segoe UI", 10, "italic"))

        # autocomplete list (hidden until needed)
        self.suggest_box = tk.Listbox(f, height=0, font=("Segoe UI", 10), activestyle="none",
                                      highlightthickness=1, highlightbackground="#9aa6c4",
                                      selectbackground=ACCENT, exportselection=False)
        self.suggest_box.bind("<<ListboxSelect>>", self.on_suggestion_pick)

        self.status_var = tk.StringVar()
        ttk.Label(f, textvariable=self.status_var, foreground=MUTED).pack(fill="x", padx=14, pady=(0, 8))

    # ---------------------------------------------------- History tab
    def _build_history_tab(self):
        f = self.history_tab
        bar = ttk.Frame(f)
        bar.pack(fill="x", padx=12, pady=10)

        ttk.Label(bar, text="Search (Trie prefix match):").pack(side="left")
        self.hist_query = tk.StringVar()
        entry = ttk.Entry(bar, textvariable=self.hist_query, width=28)
        entry.pack(side="left", padx=6)
        entry.bind("<KeyRelease>", lambda e: self.refresh_history())

        ttk.Label(bar, text="Sort:").pack(side="left", padx=(14, 2))
        self.hist_sort = tk.StringVar(value="Newest first")
        combo = ttk.Combobox(bar, textvariable=self.hist_sort, state="readonly", width=14,
                             values=["Newest first", "Oldest first", "Title (A-Z)", "Most visited"])
        combo.pack(side="left")
        combo.bind("<<ComboboxSelected>>", lambda e: self.refresh_history())

        cols = ("title", "url", "visits", "last")
        self.hist_tree = ttk.Treeview(f, columns=cols, show="headings", selectmode="extended")
        for col, text, width in (("title", "Page Title", 330), ("url", "Address", 260),
                                 ("visits", "Visits", 70), ("last", "Last Visited", 170)):
            self.hist_tree.heading(col, text=text)
            self.hist_tree.column(col, width=width, anchor="w" if col in ("title", "url") else "center")
        self.hist_tree.pack(fill="both", expand=True, padx=12)
        self.hist_tree.bind("<Double-1>", lambda e: self.open_selected_history())

        btns = ttk.Frame(f)
        btns.pack(fill="x", padx=12, pady=10)
        ttk.Button(btns, text="Open in New Tab", command=self.open_selected_history).pack(side="left", padx=3)
        ttk.Button(btns, text="Delete Selected", command=self.delete_selected_history).pack(side="left", padx=3)
        ttk.Button(btns, text="Clear All History", command=self.clear_history).pack(side="left", padx=3)
        ttk.Button(btns, text="Export to JSON...", command=self.export_history).pack(side="right", padx=3)
        self.hist_count = ttk.Label(btns, text="", foreground=MUTED)
        self.hist_count.pack(side="right", padx=10)

    # ---------------------------------------------------- Most Visited tab
    def _build_top_tab(self):
        f = self.top_tab
        bar = ttk.Frame(f)
        bar.pack(fill="x", padx=12, pady=10)
        ttk.Label(bar, text="Show the top").pack(side="left")
        self.top_n = tk.IntVar(value=5)
        spin = ttk.Spinbox(bar, from_=1, to=20, textvariable=self.top_n, width=4, command=self.refresh_top)
        spin.pack(side="left", padx=6)
        spin.bind("<KeyRelease>", lambda e: self.refresh_top())
        ttk.Label(bar, text="pages (selected with a heap: heapq.nlargest)").pack(side="left")
        ttk.Button(bar, text="Refresh", command=self.refresh_top).pack(side="right")

        cols = ("rank", "title", "url", "visits", "bar")
        self.top_tree = ttk.Treeview(f, columns=cols, show="headings", selectmode="browse")
        for col, text, width, anchor in (("rank", "#", 45, "center"), ("title", "Page Title", 300, "w"),
                                         ("url", "Address", 240, "w"), ("visits", "Visits", 70, "center"),
                                         ("bar", "Activity", 300, "w")):
            self.top_tree.heading(col, text=text)
            self.top_tree.column(col, width=width, anchor=anchor)
        self.top_tree.pack(fill="both", expand=True, padx=12)
        self.top_tree.bind("<Double-1>", lambda e: self.open_selected_top())

        btns = ttk.Frame(f)
        btns.pack(fill="x", padx=12, pady=10)
        ttk.Button(btns, text="Open in New Tab", command=self.open_selected_top).pack(side="left")

    # ---------------------------------------------------- Bookmarks tab
    def _build_bookmark_tab(self):
        f = self.bookmark_tab
        self.bm_tree = ttk.Treeview(f, columns=("title", "url"), show="headings", selectmode="extended")
        self.bm_tree.heading("title", text="Page Title")
        self.bm_tree.heading("url", text="Address")
        self.bm_tree.column("title", width=420)
        self.bm_tree.column("url", width=360)
        self.bm_tree.pack(fill="both", expand=True, padx=12, pady=(12, 0))
        self.bm_tree.bind("<Double-1>", lambda e: self.open_selected_bookmark())

        btns = ttk.Frame(f)
        btns.pack(fill="x", padx=12, pady=10)
        ttk.Button(btns, text="Open in New Tab", command=self.open_selected_bookmark).pack(side="left", padx=3)
        ttk.Button(btns, text="Remove Selected", command=self.remove_selected_bookmark).pack(side="left", padx=3)
        ttk.Button(btns, text="Bookmark Current Page", command=self.bookmark_from_tab).pack(side="left", padx=3)

    # ---------------------------------------------------- Data Structures tab
    def _build_ds_tab(self):
        f = self.ds_tab
        f.columnconfigure(0, weight=1)
        f.columnconfigure(1, weight=1)
        f.rowconfigure(1, weight=1)

        list_box = ttk.LabelFrame(f, text="Doubly Linked List - back/forward history of the ACTIVE tab")
        list_box.grid(row=0, column=0, columnspan=2, sticky="ew", padx=10, pady=(10, 6))
        self.list_canvas = tk.Canvas(list_box, height=150, bg="white", highlightthickness=0)
        hbar = ttk.Scrollbar(list_box, orient="horizontal", command=self.list_canvas.xview)
        self.list_canvas.configure(xscrollcommand=hbar.set)
        self.list_canvas.pack(fill="x", padx=4, pady=4)
        hbar.pack(fill="x")

        stack_box = ttk.LabelFrame(f, text="Stack - closed tabs (top = restored first)")
        stack_box.grid(row=1, column=0, sticky="nsew", padx=(10, 5), pady=6)
        self.stack_canvas = tk.Canvas(stack_box, width=300, height=280, bg="white", highlightthickness=0)
        self.stack_canvas.pack(fill="both", expand=True, padx=4, pady=4)

        right = ttk.Frame(f)
        right.grid(row=1, column=1, sticky="nsew", padx=(5, 10), pady=6)
        right.rowconfigure(1, weight=1)
        right.columnconfigure(0, weight=1)

        stats_box = ttk.LabelFrame(right, text="Live structure statistics")
        stats_box.grid(row=0, column=0, sticky="ew")
        self.stats_label = ttk.Label(stats_box, justify="left", font=("Consolas", 10))
        self.stats_label.pack(anchor="w", padx=8, pady=6)

        log_box = ttk.LabelFrame(right, text="Operation log (bounded queue, newest on top)")
        log_box.grid(row=1, column=0, sticky="nsew", pady=(6, 0))
        self.log_list = tk.Listbox(log_box, font=("Consolas", 9), activestyle="none", bg="white",
                                   highlightthickness=0)
        self.log_list.pack(fill="both", expand=True, padx=4, pady=4)

        cheat = ("Cheat sheet:  Linked list back/forward O(1)  |  Stack push/pop O(1)  |  "
                 "Hash map lookup O(1) avg  |  Trie prefix search O(k)  |  Heap top-n O(n log k)")
        ttk.Label(f, text=cheat, foreground=MUTED).grid(row=2, column=0, columnspan=2, pady=(2, 8))

    # =================================================================
    #  ACTIONS
    # =================================================================
    def go(self, raw: str):
        self.hide_suggestions()
        if not raw.strip():
            return
        self.engine.navigate(raw)
        self.main_nb.select(self.browser_tab)
        self.refresh_all()

    def go_back(self):
        self.engine.back()
        self.refresh_all()

    def go_forward(self):
        self.engine.forward()
        self.refresh_all()

    def reload(self):
        node = self.engine.active_tab.history.current
        if node:
            self.engine._log(f"Reload '{node.url}' (list unchanged)")
        self.refresh_all()

    def new_tab(self):
        self.engine.new_tab()
        self.main_nb.select(self.browser_tab)
        self.refresh_all()
        self.address.focus_set()

    def close_tab(self, tab_id: int):
        self.engine.close_tab(tab_id)
        self.refresh_all()

    def reopen_tab(self):
        if not self.engine.reopen_closed_tab():
            messagebox.showinfo("Reopen Closed Tab", "There are no closed tabs to restore.")
        self.main_nb.select(self.browser_tab)
        self.refresh_all()

    def switch_tab(self, tab_id: int):
        self.engine.switch_tab(tab_id)
        self.refresh_all()

    def toggle_bookmark(self):
        _, url, blank = self.engine.current_page()
        if blank:
            messagebox.showinfo("Bookmark", "Open a page first, then bookmark it.")
            return
        title = self.engine.active_tab.title()
        self.engine.toggle_bookmark(url, title)
        self.refresh_all()

    def bookmark_from_tab(self):
        _, url, blank = self.engine.current_page()
        if blank:
            messagebox.showinfo("Bookmark", "The active tab has no page yet.")
            return
        if not self.engine.is_bookmarked(url):
            self.engine.toggle_bookmark(url, self.engine.active_tab.title())
        self.refresh_all()

    # ---- autocomplete
    def on_address_typing(self, event):
        if event.keysym in ("Return", "Escape", "Tab"):
            return
        results = self.engine.suggest(self.address_var.get())
        if not results:
            self.hide_suggestions()
            return
        self._suggest_urls = [u for u, _ in results]
        self.suggest_box.delete(0, "end")
        for url, title in results:
            self.suggest_box.insert("end", f"{title}   -   {url}")
        self.suggest_box.configure(height=len(results))
        self.suggest_box.pack(fill="x", padx=12, before=self.page_container)

    def hide_suggestions(self):
        self.suggest_box.pack_forget()

    def on_suggestion_pick(self, _event):
        sel = self.suggest_box.curselection()
        if sel:
            self.go(self._suggest_urls[sel[0]])

    # ---- history tab actions
    def _open_urls_in_new_tabs(self, urls: List[str]):
        if not urls:
            return
        for url in urls:
            self.engine.new_tab()
            self.engine.navigate(url)
        self.main_nb.select(self.browser_tab)
        self.refresh_all()

    def open_selected_history(self):
        self._open_urls_in_new_tabs(list(self.hist_tree.selection()))

    def delete_selected_history(self):
        selected = self.hist_tree.selection()
        if not selected:
            messagebox.showinfo("Delete", "Select one or more history rows first.")
            return
        for url in selected:
            self.engine.delete_page(url)
        self.refresh_all()

    def clear_history(self):
        if not self.engine.stats:
            return
        if messagebox.askyesno("Clear History", "Delete ALL browsing history? Bookmarks are kept."):
            self.engine.clear_history()
            self.refresh_all()

    def export_history(self):
        path = filedialog.asksaveasfilename(defaultextension=".json", initialfile="history_export.json",
                                            filetypes=[("JSON file", "*.json")])
        if path:
            try:
                self.engine.save(path)
                messagebox.showinfo("Export", f"History saved to:\n{path}")
            except OSError as err:
                messagebox.showerror("Export failed", str(err))

    # ---- most visited / bookmark actions
    def open_selected_top(self):
        self._open_urls_in_new_tabs(list(self.top_tree.selection()))

    def open_selected_bookmark(self):
        self._open_urls_in_new_tabs(list(self.bm_tree.selection()))

    def remove_selected_bookmark(self):
        selected = self.bm_tree.selection()
        if not selected:
            messagebox.showinfo("Remove", "Select a bookmark first.")
            return
        for url in selected:
            self.engine.bookmarks.pop(url, None)
            self.engine._log(f"Bookmark removed: '{url}'")
        self.refresh_all()

    # =================================================================
    #  REFRESHING THE SCREEN
    # =================================================================
    def refresh_all(self):
        self.refresh_browser()
        self.refresh_history()
        self.refresh_top()
        self.refresh_bookmarks()
        self.refresh_ds()

    def refresh_browser(self):
        eng = self.engine
        self._draw_tabstrip()
        page, url, blank = eng.current_page()

        self.address_var.set("" if blank else url)
        hist = eng.active_tab.history
        self.back_btn.state(["!disabled"] if hist.can_back() else ["disabled"])
        self.fwd_btn.state(["!disabled"] if hist.can_forward() else ["disabled"])
        self.star_btn.configure(text="Bookmarked *" if eng.is_bookmarked(url) else "Bookmark")

        t = self.page_text
        t.configure(state="normal")
        t.delete("1.0", "end")
        if blank:
            t.insert("end", "New Tab\n", "h1")
            t.insert("end", "Type an address above, or pick a site below.\n\n", "note")
        else:
            t.insert("end", page.title + "\n", "h1")
            t.insert("end", url + "\n\n", "url")
        t.insert("end", page.body + "\n\n", "body")
        if page.links:
            t.insert("end", "Links on this page\n", "h2")
            for i, (label, target) in enumerate(page.links):
                tag = f"link{i}"
                t.insert("end", label, ("link", tag))
                t.insert("end", f"   {target}\n", "url")
                t.tag_bind(tag, "<Button-1>", lambda e, u=target: self.go(u))
                t.tag_bind(tag, "<Enter>", lambda e: t.configure(cursor="hand2"))
                t.tag_bind(tag, "<Leave>", lambda e: t.configure(cursor="arrow"))
        t.configure(state="disabled")

        back_steps, fwd_steps = hist.position()
        self.status_var.set(
            f"Tab {eng.order.index(eng.active_id) + 1} of {len(eng.order)}   |   "
            f"Back steps: {back_steps}   Forward steps: {fwd_steps}   |   "
            f"Closed tabs in stack: {len(eng.closed)}   |   Shortcuts: Ctrl+T new, Ctrl+W close, "
            f"Ctrl+Shift+T reopen, Alt+Left/Right")

    def _draw_tabstrip(self):
        for child in self.tabstrip.winfo_children():
            child.destroy()
        eng = self.engine
        for tab_id in eng.order:
            tab = eng.tabs[tab_id]
            active = tab_id == eng.active_id
            color = TAB_ACTIVE if active else TAB_IDLE
            holder = tk.Frame(self.tabstrip, bg=color, highlightthickness=1, highlightbackground="#b4bcd0")
            holder.pack(side="left", padx=(0, 3))
            title = tk.Label(holder, text=clip(tab.title(), 20), bg=color, width=20, anchor="w",
                             font=("Segoe UI", 10, "bold" if active else "normal"), cursor="hand2")
            title.pack(side="left", padx=(8, 0), pady=6)
            title.bind("<Button-1>", lambda e, i=tab_id: self.switch_tab(i))
            close = tk.Label(holder, text="x", bg=color, fg="#a33", cursor="hand2",
                             font=("Segoe UI", 10, "bold"))
            close.pack(side="left", padx=8)
            close.bind("<Button-1>", lambda e, i=tab_id: self.close_tab(i))

        ttk.Button(self.tabstrip, text="+ New Tab", command=self.new_tab).pack(side="left", padx=6)
        reopen = ttk.Button(self.tabstrip, text=f"Reopen Closed Tab ({len(eng.closed)})",
                            command=self.reopen_tab)
        reopen.pack(side="right")
        if len(eng.closed) == 0:
            reopen.state(["disabled"])

    def refresh_history(self):
        self.hist_tree.delete(*self.hist_tree.get_children())
        rows = self.engine.sorted_history(self.hist_query.get(), self.hist_sort.get())
        for url, s in rows:
            self.hist_tree.insert("", "end", iid=url,
                                  values=(s.title, url, s.visits, s.last_visit.strftime(TIME_FORMAT)))
        self.hist_count.configure(text=f"{len(rows)} of {len(self.engine.stats)} pages shown")

    def refresh_top(self):
        self.top_tree.delete(*self.top_tree.get_children())
        try:
            n = max(1, min(20, int(self.top_n.get())))
        except (tk.TclError, ValueError):
            n = 5
        for rank, (url, s) in enumerate(self.engine.top_visited(n), start=1):
            self.top_tree.insert("", "end", iid=url,
                                 values=(rank, s.title, url, s.visits, "#" * min(s.visits, 30)))

    def refresh_bookmarks(self):
        self.bm_tree.delete(*self.bm_tree.get_children())
        for url, title in self.engine.bookmarks.items():
            self.bm_tree.insert("", "end", iid=url, values=(title, url))

    def refresh_ds(self):
        self._draw_linked_list()
        self._draw_stack()
        eng = self.engine
        total_visits = sum(s.visits for s in eng.stats.values())
        self.stats_label.configure(text=(
            f"Hash map  (url -> stats) : {len(eng.stats):>4} entries\n"
            f"Hash map  (bookmarks)    : {len(eng.bookmarks):>4} entries\n"
            f"Trie      (history)      : {eng.history_trie.node_count:>4} nodes\n"
            f"Trie      (site index)   : {eng.site_index.node_count:>4} nodes\n"
            f"Linked list (this tab)   : {eng.active_tab.history.size:>4} nodes\n"
            f"Stack     (closed tabs)  : {len(eng.closed):>4} / {eng.closed.max_size}\n"
            f"Total page visits        : {total_visits:>4}"))
        self.log_list.delete(0, "end")
        for line in eng.log:
            self.log_list.insert("end", line)

    # ---- drawing the data structures
    def _draw_linked_list(self):
        c = self.list_canvas
        c.delete("all")
        hist = self.engine.active_tab.history
        nodes = hist.nodes()
        if not nodes:
            c.create_text(20, 70, anchor="w", fill=MUTED, font=("Segoe UI", 11),
                          text="Empty list - this tab has not visited any page yet. Open a page in the Browser tab.")
            c.configure(scrollregion=(0, 0, 700, 140))
            return

        w, h, gap, x0, y0 = 150, 58, 56, 20, 36
        current_x = 0
        for i, node in enumerate(nodes):
            x = x0 + i * (w + gap)
            is_current = node is hist.current
            if is_current:
                current_x = x
            c.create_rectangle(x, y0, x + w, y0 + h, fill="#d3e3ff" if is_current else "#f7f8fb",
                               outline=ACCENT if is_current else "#8a93a8", width=3 if is_current else 1)
            c.create_text(x + w / 2, y0 + 19, text=clip(node.title, 20), font=("Segoe UI", 9, "bold"))
            c.create_text(x + w / 2, y0 + 41, text=clip(node.url, 22), font=("Segoe UI", 8), fill=MUTED)
            tags = []
            if node is hist.head:
                tags.append("HEAD")
            if node is hist.tail:
                tags.append("TAIL")
            if tags:
                c.create_text(x + w / 2, y0 - 14, text=" / ".join(tags), fill="#555", font=("Segoe UI", 9, "bold"))
            if is_current:
                c.create_text(x + w / 2, y0 + h + 16, text="CURRENT", fill=ACCENT, font=("Segoe UI", 9, "bold"))
            if i < len(nodes) - 1:  # arrows in both directions: next and prev
                c.create_line(x + w, y0 + 20, x + w + gap, y0 + 20, arrow="last", width=2, fill="#444")
                c.create_line(x + w + gap, y0 + 40, x + w, y0 + 40, arrow="last", width=2, fill="#999")

        total = x0 + len(nodes) * (w + gap)
        c.configure(scrollregion=(0, 0, total, 140))
        c.xview_moveto(max(0.0, (current_x - 250) / total))

    def _draw_stack(self):
        c = self.stack_canvas
        c.delete("all")
        items = self.engine.closed.items()
        if not items:
            c.create_text(150, 130, text="Stack is empty.\nClose a tab that has visited\na page to push it here.",
                          fill=MUTED, justify="center", font=("Segoe UI", 10))
            return
        h, base = 24, 270
        for i, tab in enumerate(items):  # bottom -> top
            y = base - (i + 1) * (h + 3)
            top = i == len(items) - 1
            c.create_rectangle(30, y, 250, y + h, fill="#ffe9bf" if top else "#f7f8fb",
                               outline="#c98a00" if top else "#8a93a8", width=2 if top else 1)
            c.create_text(140, y + h / 2, text=clip(tab.title(), 30), font=("Segoe UI", 9, "bold" if top else "normal"))
            if top:
                c.create_text(262, y + h / 2, text="TOP", anchor="w", fill="#c98a00", font=("Segoe UI", 9, "bold"))
        c.create_line(24, base, 256, base, width=3, fill="#444")

    # =================================================================
    def on_close(self):
        try:
            self.engine.save(SAVE_FILE)
        except OSError:
            pass
        self.destroy()


def main():
    app = BrowserApp()
    app.mainloop()


if __name__ == "__main__":
    main()
