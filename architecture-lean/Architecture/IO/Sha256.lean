import Std

namespace Architecture.IO

/-- Pure Lean SHA-256 used for report integrity fields (model, policy, inputs). -/
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
  0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
  0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
  0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
  0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
  0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def sha256WordAt (bytes : List UInt8) (off : Nat) : UInt32 :=
  let b (i : Nat) : Nat := (bytes.getD (off + i) 0).toNat
  UInt32.ofNat (b 0 * 16777216 + b 1 * 65536 + b 2 * 256 + b 3)

def sha256Pad (bytes : List UInt8) : List UInt8 :=
  let len := bytes.length
  let bitLen := len * 8
  let zeroCount := (55 - len % 64 + 64) % 64
  let lengthBytes := (List.range 8).map (fun i =>
    UInt8.ofNat ((bitLen / (256 ^ (7 - i))) % 256))
  bytes ++ [0x80] ++ List.replicate zeroCount 0 ++ lengthBytes

def sha256Chunk (bytes : List UInt8) (start : Nat) : List UInt8 :=
  (bytes.drop start).take 64

def sha256BlockCount (bytes : List UInt8) : Nat :=
  bytes.length / 64

def sha256Schedule (block : List UInt8) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    w := w.push (sha256WordAt block (i * 4))
  for i in [16:64] do
    let w15 := w.getD (i - 15) 0
    let w2 := w.getD (i - 2) 0
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    let next := w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1
    w := w.push next
  return w

def sha256Compress (h : Array UInt32) (block : List UInt8) : Array UInt32 := Id.run do
  let w := sha256Schedule block
  let mut a := h.getD 0 0
  let mut b := h.getD 1 0
  let mut c := h.getD 2 0
  let mut d := h.getD 3 0
  let mut e := h.getD 4 0
  let mut f := h.getD 5 0
  let mut g := h.getD 6 0
  let mut hh := h.getD 7 0
  for i in [0:64] do
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := hh + s1 + ch + sha256K.getD i 0 + w.getD i 0
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    let newA := temp1 + temp2
    let newE := d + temp1
    hh := g
    g := f
    f := e
    e := newE
    d := c
    c := b
    b := a
    a := newA
  return #[h.getD 0 0 + a, h.getD 1 0 + b, h.getD 2 0 + c, h.getD 3 0 + d,
           h.getD 4 0 + e, h.getD 5 0 + f, h.getD 6 0 + g, h.getD 7 0 + hh]

def sha256HexOfBytes (bytes : List UInt8) : String := Id.run do
  let padded := sha256Pad bytes
  let mut h : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  for i in [0:sha256BlockCount padded] do
    h := sha256Compress h (sha256Chunk padded (i * 64))
  let hexWord (n : UInt32) : String :=
    let digits := String.ofList (Nat.toDigits 16 n.toNat)
    String.ofList (List.replicate (8 - digits.length) '0') ++ digits
  return (h.toList.map hexWord).foldl (· ++ ·) ""

def sha256Hex (s : String) : String :=
  sha256HexOfBytes s.toUTF8.toList

end Architecture.IO
