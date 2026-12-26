import Std

namespace Architecture.IO

/-- Pure Lean SHA-256 used for report integrity fields (model, policy, inputs).

The implementation works on `Array UInt8` throughout, so every byte read is an
O(1) indexed access; padding, scheduling and compression never rescan the
input. -/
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

/-- Big-endian 32-bit word built from four O(1) indexed byte reads. -/
def sha256WordAt (bytes : Array UInt8) (off : Nat) : UInt32 :=
  let b (i : Nat) : UInt32 := UInt32.ofNat (bytes.getD (off + i) 0).toNat
  b 0 <<< 24 ||| b 1 <<< 16 ||| b 2 <<< 8 ||| b 3

/-- FIPS 180-4 padding: append `0x80`, zero-fill to 56 mod 64, append the
64-bit big-endian message bit length. Built with `push`/`append`, which are
O(1) amortized per byte. The length bytes are unrolled (no loop) and the
zero count is computed as `(55 + 64 - len % 64) % 64`, so the definition is
reducible by the kernel and message lengths with `len % 64 ≥ 56` (where a
plain `55 - len % 64` would truncate in `Nat`) pad correctly. -/
def sha256Pad (bytes : Array UInt8) : Array UInt8 :=
  let len := bytes.size
  let bitLen := len * 8
  let zeroCount := (55 + 64 - len % 64) % 64
  let p1 := (bytes.push 0x80).append (Array.replicate zeroCount (0 : UInt8))
  let b7 : UInt8 := UInt8.ofNat ((bitLen / (256 ^ 7)) % 256)
  let b6 : UInt8 := UInt8.ofNat ((bitLen / (256 ^ 6)) % 256)
  let b5 : UInt8 := UInt8.ofNat ((bitLen / (256 ^ 5)) % 256)
  let b4 : UInt8 := UInt8.ofNat ((bitLen / (256 ^ 4)) % 256)
  let b3 : UInt8 := UInt8.ofNat ((bitLen / (256 ^ 3)) % 256)
  let b2 : UInt8 := UInt8.ofNat ((bitLen / (256 ^ 2)) % 256)
  let b1 : UInt8 := UInt8.ofNat ((bitLen / 256) % 256)
  let b0 : UInt8 := UInt8.ofNat (bitLen % 256)
  p1.push b7 |>.push b6 |>.push b5 |>.push b4 |>.push b3 |>.push b2 |>.push b1 |>.push b0

/-- Message schedule for the 64-byte block of `padded` starting at byte
offset `off`. Reads each word with O(1) indexing. -/
def sha256Schedule (padded : Array UInt8) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    w := w.push (sha256WordAt padded (off + i * 4))
  for i in [16:64] do
    let w15 := w.getD (i - 15) 0
    let w2 := w.getD (i - 2) 0
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.push (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)
  return w

/-- Compression function for the 64-byte block of `padded` starting at byte
offset `off`. -/
def sha256Compress (h : Array UInt32) (padded : Array UInt8) (off : Nat) : Array UInt32 := Id.run do
  let w := sha256Schedule padded off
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

/-- Core SHA-256 over an array of bytes. The padded message is processed
block by block; each block is read directly from the padded array by index,
so the whole run is O(n). -/
def sha256HexOfArray (bytes : Array UInt8) : String := Id.run do
  let padded := sha256Pad bytes
  let blockCount := padded.size / 64
  let mut h : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  for i in [0:blockCount] do
    h := sha256Compress h padded (i * 64)
  let hexWord (n : UInt32) : String :=
    let digits := String.ofList (Nat.toDigits 16 n.toNat)
    String.ofList (List.replicate (8 - digits.length) '0') ++ digits
  return (h.toList.map hexWord).foldl (· ++ ·) ""

/-- SHA-256 of a `ByteArray`: uses its underlying array directly, so this
is O(1) zero-copy (no list round-trip). -/
def sha256HexOfByteArray (bytes : ByteArray) : String :=
  sha256HexOfArray bytes.data

/-- SHA-256 of a list of bytes (public API kept for existing callers). -/
def sha256HexOfBytes (bytes : List UInt8) : String :=
  sha256HexOfArray bytes.toArray

/-- SHA-256 of a string's UTF-8 encoding (public API kept for existing
callers, e.g. `CheckMain` report integrity fields). -/
def sha256Hex (s : String) : String :=
  sha256HexOfByteArray s.toUTF8

/-- All four NIST FIPS 180-4 SHA-256 test vectors, as an executable check:
the empty string, `"abc"`, the 56-byte two-block message, and 64 `'a'`s
(one full data block plus a padding-only block). Full-digest equalities do
not reduce in the kernel (`String.toUTF8` and the `Array`/`for`-loop
machinery are irreducible there), so the vectors are checked at runtime by
`sha256VectorsOk`, which `Main` (the `architecture-demo` executable) runs on
every start and fails with a non-zero exit if any digest differs. -/
def sha256VectorsOk : Bool :=
  sha256Hex "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
  sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
  sha256Hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
    == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" &&
  sha256Hex (String.ofList (List.replicate 64 'a'))
    == "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"

/-- Kernel-checked structural facts: the round-constant table has 64
entries and the (loop-free) padding produces the exact FIPS 180-4 padded
blocks for the empty message and for `"abc"`, all proved by `decide`. -/
theorem sha256K_size : sha256K.size = 64 := by decide

theorem sha256Pad_empty :
    sha256Pad #[] = #[128] ++ Array.replicate 55 (0 : UInt8) ++ #[0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem sha256Pad_abc :
    sha256Pad #[0x61, 0x62, 0x63]
      = #[97, 98, 99, 128] ++ Array.replicate 52 (0 : UInt8) ++ #[0, 0, 0, 0, 0, 0, 0, 24] := by decide

end Architecture.IO
