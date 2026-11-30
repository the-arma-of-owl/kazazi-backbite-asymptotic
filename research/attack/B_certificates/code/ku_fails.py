import re, sys
B = '/home/user/matematik/kazazi/attack/B_certificates'
out = []
for p in (0, 1):
    lines = open(B + '/data/ku_p%d.txt' % p).read().split('\n')
    for l in open(B + '/logs/ku_rotb_d2_p%d.log' % p):
        m = re.match(r'world (\d+): FAIL', l)
        if m: out.append(lines[int(m.group(1))])
open(B + '/data/ku_fails_d2.txt', 'w').write('\n'.join(out) + '\n')
print('KU failures (rotb, depth 2):', len(out))
