from math import comb as C
def shadow(b):
    v=0
    for i in range(7,0,-1):
        if not b: break
        j=i
        while C(j+1,i)<=b: j+=1
        b-=C(j,i)
        if i>=5:v+=C(j,i-4)
    return v
print(max((120-shadow(b)+2*b,b) for b in range(1,121) if b<=120-shadow(b)))
for a in range(6):
 print(a,sum(w*(C(6,i)*C(20,4-i)-C(1+a,i)*C(20-a,4-i)) for i,w in enumerate([91,100,100]))+100)
print(152019*100-9*20349)
def avoid(i,h):
    return C(21-i,4)+(5-h)*C(21-i,3)
bounds=[]
for i in range(6):
 for j in range(i,6):
  for x in range(i+1):
   for y in range(6-j):
    if x+y>4 or 10-i-j-y>5 or x==4:continue
    value=avoid(0,0)-avoid(i,5-i)-avoid(j,5-j)+avoid(i+j-x,10-i-j-y)
    if value+23>6449:bounds.append((i,j,x,y,value))
print(bounds)
assert all(x+y==4 and x==3 and v+23<=6518 for i,j,x,y,v in bounds)
for i in range(6):
 for j in range(i,6):
  for x in range(i+1):
   for y in range(6-j):
    if x+y>4 or 10-i-j-y>5 or x==4:continue
    v=avoid(0,0)-avoid(i,5-i)-avoid(j,5-j)+avoid(i+j-x,10-i-j-y)+23
    assert v<=6348 or (x+y==4 and x==3 and v<=6518), (i,j,x,y,v)
assert 10*8553+4*6518+6*6348<150187.59
assert 8*8553+3*7848+4*6518+5*6348<150187.59
assert 12*23+8*420<45*C(9,3)
assert 9+2*23+7*600+2*550<5400
for i in (4,5):
 assert avoid(0,0)-2*avoid(i-1,6-i)-avoid(4,1)+2*avoid(i,6-i)+23<=6348
assert max(120-shadow(b)+2*b for b in range(1,121) if b<=120-shadow(b))==108
assert 252>126+55
assert 27*12>6518-6348
for i in range(1,7):
 for a in range(4):
  if a>i or 3-a>6-i: continue
  cost=avoid(0,0)+2*avoid(i,6-i)+23
  if a:cost-=a*avoid(i-1,6-i)
  if a<3:cost-=(3-a)*avoid(i,5-i)
  print(i,a,cost)
  assert cost<=6348
