import Lean

/-! A table-free Q40 chirp producer exercised by one kernel check.

The packets contain shifted cosine and sine fields. All angle construction,
polynomial evaluation and sign selection are packed integer operations. The
reference evaluator only supplies comparison targets for the probes. -/

namespace ChebyshevCertificates.Chirp

def repeatPow (v span : Nat) (k : Nat) : Nat := Id.run do
  let mut x := v
  let mut width := span
  for _ in [0:k] do
    x := x + (x <<< width)
    width := width * 2
  return x

def hadamardPacked (word nprec pa pb lo : Nat) : Nat := Id.run do
  let mut x := 0
  let mask := (1 <<< word) - 1
  for l in [0:nprec] do
    let mm := ((pb >>> l) &&& lo)*mask
    x := x + ((pa &&& mm) <<< l)
  return x



def tau : Int := 1768559438007110
def scale : Int := 281474976710656
def width : Nat := 104
def qbits : Nat := 40
def q40 : Nat := 1 <<< qbits
def offset : Nat := 8*q40
def pi40 : Nat := (tau.toNat + 256) >>> 9

def factor : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factor n

def coefficient (e : Nat) : Nat :=
  let den := q40^e * factor e
  (pi40^e * q40 + den/2)/den

/-- The packet `0,1,...,2^k-1` from one balanced recurrence. -/
def indices : Nat → Nat
  | 0 => 0
  | k+1 =>
    let n := 2^k
    let lower := indices k
    lower + ((lower+n*repeatPow 1 width k) <<< (width*n))

def clip (p l bits : Nat) : Nat := p &&& (l*((1 <<<bits)-1))

def roundedShift (p l frac : Nat) : Nat :=
  clip ((p+l*(1 <<<(frac-1))) >>>frac) l (width-frac)

def timesSmall (a b l prec : Nat) : Nat := hadamardPacked width prec a b l

def timesQ (a b l : Nat) : Nat := roundedShift (timesSmall a b l (qbits+1)) l qbits

/-- Tails alternate from index at least 1. Successive quantized coefficient
magnitudes decrease, which permits each subtraction in a nonnegative field. -/
def alternatingTail (z l parity : Nat) : Nat := Id.run do
  let mut rem := 0
  for j in [0:12] do
    let k := 12-j
    rem := coefficient (2*k+parity)*l-timesQ rem z l
  return rem

def chirpPackets (k : Nat) : Nat × Nat := Id.run do
  let n := 2^k
  let l := repeatPow 1 width k
  let i := indices k
  let m := clip (timesSmall i i l k) l (k+1)
  let fullMask := l*((1 <<<width)-1)
  let negative := ((m >>> k) &&& l)*((1 <<<width)-1)
  let positive := fullMask-negative
  let folded := (positive &&& m) + (negative &&& (2*n*l-m))
  let t := folded <<< (qbits-k)
  let z := timesQ t t l
  let c := (q40+offset)*l-timesQ (alternatingTail z l 0) z l
  let sinPoly := (pi40+offset)*l-timesQ (alternatingTail z l 1) z l
  let sPos := offset*l+timesQ sinPoly t l-8*t
  let s := (positive &&& sPos) + (negative &&& (2*offset*l-sPos))
  return (c,s)

def qround (x d : Int) : Int :=
  if x < 0 then -((-x+d/2)/d) else (x+d/2)/d

def reference (k j : Nat) : Int × Int := Id.run do
  let n := 2^k
  let theta := qround (((j*j%(2*n) : Nat) : Int)*tau) (2*n : Nat)
  let a := theta-qround theta tau*tau
  let a2 := qround (a*a) scale
  let mut c := scale
  let mut s := a
  let mut cs := c
  let mut ss := s
  for i in [1:16] do
    let j : Int := i
    c := qround (-c*a2) (scale*(2*j-1)*(2*j))
    s := qround (-s*a2) (scale*(2*j)*(2*j+1))
    cs := cs+c
    ss := ss+s
  return (qround cs 256,qround ss 256)

def field (x j : Nat) : Int :=
  (((x >>>(width*j)) &&& ((1 <<<width)-1) : Nat) : Int)-(offset : Int)

def maxDiffOf (k checks : Nat) (packet : Nat × Nat) : Nat := Id.run do
  let n := 2^k
  let (c,s) := packet
  let mut err := 0
  for j in [0:checks] do
    let i := if checks>=n then j else (8191*j+17)%n
    let (cr,sr) := reference k i
    err := max err (max (cr-field c i).natAbs (sr-field s i).natAbs)
  return err

def maxDiff (k checks : Nat) : Nat := maxDiffOf k checks (chirpPackets k)

def wholeBox (k : Nat) (p : Nat) : Bool :=
  let ones := repeatPow 1 width k
  let mask := ones*(1 <<<(width-1))
  let cap := (offset+q40+24)*ones
  let floor := (offset-q40-24)*ones
  ((mask+cap-p) &&& mask == mask) && ((mask+p-floor) &&& mask == mask)

/-- Representative kernel test: compute the entire chirp, guard every
value, and compare 64 spread angles with the scalar reference. -/
def kernelProbe (k : Nat) : Bool :=
  let p := chirpPackets k
  wholeBox k p.1 && wholeBox k p.2 && decide (maxDiffOf k 64 p ≤ 24)

set_option maxHeartbeats 0 in
example : maxDiff 6 64 ≤ 24 := by decide +kernel

end ChebyshevCertificates.Chirp
