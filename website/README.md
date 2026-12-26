# The website

`index.html` is an interactive explanation of Doppio and of Multithreaded Doppio: one page, no server.

| File | What |
|---|---|
| `content.md` | the text, with a mark where each figure goes |
| `figures.js` | the figures and the texts in them |
| `style.html` | fonts and styles |
| `ask.html` | the panel for questions; its button appears only where the page can reach Claude |
| `build.py` | makes `index.html` from the other files; also holds the captions and the overview table |

```bash
(cd website && python3 build.py)
```

The page says what is proved and what is not. When the status in `PLAN-parallel.md` changes, change section 15 and the
overview table as well.
