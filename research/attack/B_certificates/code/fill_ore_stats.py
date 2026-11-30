"""Fill the STATS/STATUS placeholders of ORE_PROOF.md and ore_release/README.md from the release logs."""
import json, gzip, collections, re, shutil, datetime
B = '/home/user/matematik/kazazi/attack/B_certificates'
R = B + '/ore_release'
d = json.load(gzip.open(R + '/certs/ore_certs.json.gz', 'rt'))
def depth(n): return 0 if n['t'] != 'split' else 1 + max(depth(c) for c in n['ch'])
dh = sorted(collections.Counter(depth(r['cert']) for r in d['roots']).items())
ver = open(R + '/logs/verify_ore.log').read().strip().splitlines()[-1]
cov = open(R + '/logs/coverage_ore.log').read().strip().splitlines()[-1]
m = re.search(r"VERIFIED roots=(\d+) (\{.*\})", ver)
nroots = int(m.group(1)) if m else 0
st = eval(m.group(2)) if m else {}
rep = ''
try: rep = open(R + '/logs/replay_ore.log').read().strip().splitlines()[-1]
except Exception: pass
mut = ''
try: mut = open(R + '/logs/mutation_ore.log').read().strip().splitlines()[-1]
except Exception: pass
now = datetime.datetime.now().strftime('%d %b %Y %H:%M')
stats = """**Statistics (VERIFIED-BY-CHECKER, `logs/verify_ore.log`, `logs/coverage_ore.log`).** %d certificates
(split depth: %s). %d Ore splits with %d recomputed cases, %d leaves, %d leaf steps (%d of them Rule R). No finite
leaves, no suffix induction. Checker: `%s`. Coverage: `%s`.

**Tests (TESTED).**
- Replay on random Ore graphs H + universal b (`src/replay.py` mode `kuore`; edge-minimal H with σ₂(H) ≥ m − 1,
  most with a vertex of degree < (m−1)/2, i.e. outside KD): `%s`.
- Mutation tests of the Ore checker (`src/mutate_ore.py`): `%s`.
- Brute force with independent code (`src/rconn.c`, `src/ore_filter.py`): R(H) is connected for every H with
  σ₂(H) ≥ m − 1, m = 4, …, 9 (4, 12, 35, 178, 1214, 18 316 graphs).
- Agent D's independent Ore checker accepted the first 3540 roots; its audit of the final set (with Rule N) is
  pending.""" % (
    nroots, ', '.join('%d: %d' % kv for kv in dh), st.get('split', 0), st.get('cases', 0), st.get('leaf', 0),
    st.get('steps', 0), st.get('rotb', 0), ver, cov, rep or 'pending', mut or 'pending')
status = "Status (%s): `%s`; `%s`." % (now, ver.split(' {')[0], cov)
for fn, ph, tag, txt in ((B + '/ORE_PROOF.md', 'STATS_PLACEHOLDER', 'STATS', stats), (R + '/README.md', 'STATUS_PLACEHOLDER', 'STATUS', status)):
    s = open(fn).read(); a, b = '<!--%s-->' % tag, '<!--/%s-->' % tag
    block = a + '\n' + txt + '\n' + b
    if ph in s: s = s.replace(ph, block)
    else: s = re.sub(re.escape(a) + '.*?' + re.escape(b), lambda m_: block, s, flags=re.S)
    open(fn, 'w').write(s)
shutil.copy(B + '/ORE_PROOF.md', R + '/ORE_PROOF.md')
print(status)
