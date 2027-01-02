import Std
namespace Vesper.NestedRelay
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Desc where
  kind : Nat
  width : Nat
  offset : Nat
  deriving DecidableEq, Repr
structure Cut where
  inputs : Nat
  left : Array Nat
  right : Array Nat
  wires : Array Nat
  kids : Array Desc
  labels : Array Nat
  loanPath : Array Nat
  reach : Nat
  assumed : Nat
  falsity : Nat

def literal (p : Cut) (enabled : List Nat) (a : Array Bool) (n : Nat) : Option Bool :=
  let i := n / 2
  if i = 0 then none else
    if i ≤ p.inputs then some (enabled.contains i != (n % 2 == 1)) else
      (a[i-p.inputs-1]?).map (fun v => v != (n % 2 == 1))

def build (p : Cut) (enabled : List Nat) : Option (Array Bool) :=
  if p.left.size != p.right.size then none else
    (List.range p.left.size).foldl (fun oa i => do
      let a ← oa
      let l ← literal p enabled a p.left[i]!
      let r ← literal p enabled a p.right[i]!
      pure (a.push (l && r))) (some #[])

def path (p : Cut) (root : Desc) : List Nat → Option Desc
  | [] => some root
  | k :: ks => do
    if root.kind != 7 || k >= root.width then none else
      let child ← p.kids[root.offset+k]?
      path p child ks

def wordBits (p : Cut) (enabled : List Nat) (gates : Array Bool) (v : Desc) : Option (List Bool) :=
  if v.kind != 1 || v.width = 0 || v.width > 64 || v.offset + v.width > p.wires.size then none else
    (List.range v.width).mapM (fun i => literal p enabled gates p.wires[v.offset+i]!)

def word (p : Cut) (enabled : List Nat) (gates : Array Bool) (v : Desc) : Option Nat := do
  let bits ← wordBits p enabled gates v
  pure (bits.foldr (fun b n => (if b then 1 else 0) + 2*n) 0)

def readWords (p : Cut) (enabled : List Nat) (a b : Desc) : Option (Nat × Nat) := do
  let g ← build p enabled
  let x ← word p enabled g a
  let y ← word p enabled g b
  pure (x,y)

def readBits (p : Cut) (enabled : List Nat) (v : Desc) : Option (List Bool) := do
  let g ← build p enabled
  wordBits p enabled g v

def signal (p : Cut) (enabled : List Nat) (n : Nat) : Option Bool := do
  let g ← build p enabled
  literal p enabled g n

structure LoanObservation where
  slot : Nat
  first : Nat
  count : Nat
  writes : Nat
  saved : Desc
  current : Desc
  deriving DecidableEq
def loanRoute (p : Cut) (l : LoanObservation) : List Nat :=
  (p.loanPath.extract l.first (l.first+l.count)).toList

def ready100 : Cut := ⟨4096, #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248], #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254], #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194], #[⟨1,8,16⟩,⟨1,8,24⟩], #[22,24], #[0,1], 8195, 8195, 8194⟩
def final100 : Cut := ⟨4096, #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248,18,19,8259,20,21,8265,8262,22,23,8273,8270,24,25,8281,8278,26,27,8289,8286,28,29,8297,8294,30,31,8305,8302,32,33,8313,8310,34,35,8321,36,37,8327,8324,38,39,8335,8332,40,41,8343,8340,42,43,8351,8348,44,45,8359,8356,46,47,8367,8364,48,49,8375,8372,8318], #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254,8195,8194,8261,8194,8195,8267,8268,8195,8194,8275,8276,8194,8195,8283,8284,8195,8194,8291,8292,8194,8195,8299,8300,8195,8194,8307,8308,8195,8194,8315,8316,8194,8195,8323,8194,8195,8329,8330,8195,8194,8337,8338,8195,8194,8345,8346,8195,8194,8353,8354,8195,8194,8361,8362,8195,8194,8369,8370,8195,8194,8377,8378,8380], #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48], #[⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,40⟩], #[22,24,22,24,22,24], #[0,1], 8195, 8382, 8194⟩
def publish100 : Cut := ⟨4096, #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248,18,19,8259,20,21,8265,8262,22,23,8273,8270,24,25,8281,8278,26,27,8289,8286,28,29,8297,8294,30,31,8305,8302,32,33,8313,8310], #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254,8195,8194,8261,8194,8195,8267,8268,8195,8194,8275,8276,8194,8195,8283,8284,8195,8194,8291,8292,8194,8195,8299,8300,8195,8194,8307,8308,8195,8194,8315,8316], #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194,18,20,22,24,26,28,30,32], #[⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,24⟩], #[22,24,22,24], #[0,1], 8195, 8318, 8194⟩
def oldOn100 : List Nat := []
def newOn100 : List Nat := [10,12,14,17,18]
def wrongOn100 : List Nat := [9,10,18,20,22]
def old100_0 : Desc := ⟨1,8,16⟩
def new100_0 : Desc := ⟨1,8,32⟩
def readyRoot100_0 : Desc := ⟨7,2,0⟩
def finalRoot100_0 : Desc := ⟨7,2,4⟩
def route100_0 : List Nat := [0]
def loan100_0 : LoanObservation := ⟨0,0,1,1, ⟨1,8,16⟩, ⟨1,8,16⟩⟩
theorem route100_0_ok : loanRoute final100 loan100_0 = route100_0 ∧ loan100_0.slot = 0 ∧ loan100_0.writes = 1 ∧ loan100_0.saved = old100_0 ∧ loan100_0.current = old100_0 ∧ path ready100 readyRoot100_0 route100_0 = some old100_0 ∧ path final100 finalRoot100_0 route100_0 = some new100_0 := by decide +kernel
theorem fact100_0_ok : signal final100 newOn100 8195 = some true ∧ signal final100 newOn100 8195 = some true ∧ signal final100 newOn100 8318 = some true := by decide +kernel
theorem fact100_0_wrong : signal final100 wrongOn100 8318 = some false := by decide +kernel
def old100_1 : Desc := ⟨1,8,24⟩
def new100_1 : Desc := ⟨1,8,40⟩
def readyRoot100_1 : Desc := ⟨7,2,0⟩
def finalRoot100_1 : Desc := ⟨7,2,4⟩
def route100_1 : List Nat := [1]
def loan100_1 : LoanObservation := ⟨0,1,1,1, ⟨1,8,24⟩, ⟨1,8,24⟩⟩
theorem route100_1_ok : loanRoute final100 loan100_1 = route100_1 ∧ loan100_1.slot = 0 ∧ loan100_1.writes = 1 ∧ loan100_1.saved = old100_1 ∧ loan100_1.current = old100_1 ∧ path ready100 readyRoot100_1 route100_1 = some old100_1 ∧ path final100 finalRoot100_1 route100_1 = some new100_1 := by decide +kernel
theorem fact100_1_ok : signal final100 newOn100 8195 = some true ∧ signal final100 newOn100 8195 = some true ∧ signal final100 newOn100 8380 = some true := by decide +kernel
theorem fact100_1_wrong : signal final100 wrongOn100 8380 = some false := by decide +kernel
def selectedFormals100 : List (Nat × Nat × Nat) := [(2, 22, 1),(3, 24, 1)]
def entryFormals100 : List (Nat × Nat × Nat) := []
theorem words100_before : readWords ready100 oldOn100 old100_0 old100_1 = some (3,42) := by decide +kernel
theorem words100_after : readWords final100 newOn100 new100_0 new100_1 = some (42,3) := by decide +kernel
theorem reach100_ok : signal ready100 oldOn100 ready100.reach = some true ∧ signal ready100 oldOn100 ready100.assumed = some true ∧ signal final100 newOn100 final100.reach = some true ∧ signal final100 newOn100 final100.assumed = some true ∧ signal final100 newOn100 final100.falsity = some false := by decide +kernel
theorem wrong100_reject : signal final100 wrongOn100 final100.assumed = some false := by decide +kernel
theorem ordered100_publication : path publish100 ⟨7,2,2⟩ route100_0 = some new100_0 ∧ path publish100 ⟨7,2,2⟩ route100_1 = some old100_1 := by decide +kernel
def ready101 : Cut := ⟨4096, #[2,19,18,8197,21,20,8203,8200,23,22,8211,8208,25,24,8219,8216,27,26,8227,8224,29,28,8235,8232,31,30,8243,8240,33,32,8251,8248,3,2,8259,5,4,8265,8262,7,6,8273,8270,9,8,8281,8278,11,10,8289,8286,13,12,8297,8294,15,14,8305,8302,17,16,8313,8310], #[3,34,35,8199,36,37,8205,8206,38,39,8213,8214,40,41,8221,8222,42,43,8229,8230,44,45,8237,8238,46,47,8245,8246,48,49,8253,8254,50,51,8261,52,53,8267,8268,54,55,8275,8276,56,57,8283,8284,58,59,8291,8292,60,61,8299,8300,62,63,8307,8308,64,65,8315,8316], #[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64], #[], #[], #[], 8195, 8195, 8194⟩
def final101 : Cut := ⟨4096, #[2,19,18,8197,21,20,8203,8200,23,22,8211,8208,25,24,8219,8216,27,26,8227,8224,29,28,8235,8232,31,30,8243,8240,33,32,8251,8248,3,2,8259,5,4,8265,8262,7,6,8273,8270,9,8,8281,8278,11,10,8289,8286,13,12,8297,8294,15,14,8305,8302,17,16,8313,8310,19,18,8321,21,20,8327,8324,23,22,8335,8332,25,24,8343,8340,27,26,8351,8348,29,28,8359,8356,31,30,8367,8364,33,32,8375,8372,3,2,8383,5,4,8389,8386,7,6,8397,8394,9,8,8405,8402,11,10,8413,8410,13,12,8421,8418,15,14,8429,8426,17,16,8437,8434,8380], #[3,34,35,8199,36,37,8205,8206,38,39,8213,8214,40,41,8221,8222,42,43,8229,8230,44,45,8237,8238,46,47,8245,8246,48,49,8253,8254,50,51,8261,52,53,8267,8268,54,55,8275,8276,56,57,8283,8284,58,59,8291,8292,60,61,8299,8300,62,63,8307,8308,64,65,8315,8316,66,67,8323,68,69,8329,8330,70,71,8337,8338,72,73,8345,8346,74,75,8353,8354,76,77,8361,8362,78,79,8369,8370,80,81,8377,8378,82,83,8385,84,85,8391,8392,86,87,8399,8400,88,89,8407,8408,90,91,8415,8416,92,93,8423,8424,94,95,8431,8432,96,97,8439,8440,8442], #[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96], #[], #[], #[], 8195, 8444, 8194⟩
def publish101 : Cut := ⟨4096, #[2,19,18,8197,21,20,8203,8200,23,22,8211,8208,25,24,8219,8216,27,26,8227,8224,29,28,8235,8232,31,30,8243,8240,33,32,8251,8248,3,2,8259,5,4,8265,8262,7,6,8273,8270,9,8,8281,8278,11,10,8289,8286,13,12,8297,8294,15,14,8305,8302,17,16,8313,8310,19,18,8321,21,20,8327,8324,23,22,8335,8332,25,24,8343,8340,27,26,8351,8348,29,28,8359,8356,31,30,8367,8364,33,32,8375,8372], #[3,34,35,8199,36,37,8205,8206,38,39,8213,8214,40,41,8221,8222,42,43,8229,8230,44,45,8237,8238,46,47,8245,8246,48,49,8253,8254,50,51,8261,52,53,8267,8268,54,55,8275,8276,56,57,8283,8284,58,59,8291,8292,60,61,8299,8300,62,63,8307,8308,64,65,8315,8316,66,67,8323,68,69,8329,8330,70,71,8337,8338,72,73,8345,8346,74,75,8353,8354,76,77,8361,8362,78,79,8369,8370,80,81,8377,8378], #[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80], #[], #[], #[], 8195, 8380, 8194⟩
def oldOn101 : List Nat := [1,2,10,12,14]
def newOn101 : List Nat := [1,2,10,12,14,34,36,38,41,42]
def wrongOn101 : List Nat := [1,2,10,12,14,33,34,42,44,46]
def old101_0 : Desc := ⟨1,8,0⟩
def new101_0 : Desc := ⟨1,8,32⟩
def readyRoot101_0 : Desc := ⟨1,8,0⟩
def finalRoot101_0 : Desc := ⟨1,8,32⟩
def route101_0 : List Nat := []
def loan101_0 : LoanObservation := ⟨0,0,0,1, ⟨1,8,0⟩, ⟨1,8,0⟩⟩
theorem route101_0_ok : loanRoute final101 loan101_0 = route101_0 ∧ loan101_0.slot = 0 ∧ loan101_0.writes = 1 ∧ loan101_0.saved = old101_0 ∧ loan101_0.current = old101_0 ∧ path ready101 readyRoot101_0 route101_0 = some old101_0 ∧ path final101 finalRoot101_0 route101_0 = some new101_0 := by decide +kernel
theorem fact101_0_ok : signal final101 newOn101 8195 = some true ∧ signal final101 newOn101 8195 = some true ∧ signal final101 newOn101 8380 = some true := by decide +kernel
theorem fact101_0_wrong : signal final101 wrongOn101 8380 = some false := by decide +kernel
def old101_1 : Desc := ⟨1,8,8⟩
def new101_1 : Desc := ⟨1,8,40⟩
def readyRoot101_1 : Desc := ⟨1,8,8⟩
def finalRoot101_1 : Desc := ⟨1,8,40⟩
def route101_1 : List Nat := []
def loan101_1 : LoanObservation := ⟨1,0,0,1, ⟨1,8,8⟩, ⟨1,8,8⟩⟩
theorem route101_1_ok : loanRoute final101 loan101_1 = route101_1 ∧ loan101_1.slot = 1 ∧ loan101_1.writes = 1 ∧ loan101_1.saved = old101_1 ∧ loan101_1.current = old101_1 ∧ path ready101 readyRoot101_1 route101_1 = some old101_1 ∧ path final101 finalRoot101_1 route101_1 = some new101_1 := by decide +kernel
theorem fact101_1_ok : signal final101 newOn101 8195 = some true ∧ signal final101 newOn101 8195 = some true ∧ signal final101 newOn101 8442 = some true := by decide +kernel
theorem fact101_1_wrong : signal final101 wrongOn101 8442 = some false := by decide +kernel
def selectedFormals101 : List (Nat × Nat × Nat) := [(0, 22, 1),(1, 24, 1)]
def entryFormals101 : List (Nat × Nat × Nat) := [(2, 22, 1),(3, 24, 1)]
theorem entry101_0_ok : (Desc.mk 1 8 0) = old101_0 ∧ (Desc.mk 1 8 0) = old101_0 := by decide +kernel
theorem entry101_1_ok : (Desc.mk 1 8 8) = old101_1 ∧ (Desc.mk 1 8 8) = old101_1 := by decide +kernel
theorem words101_before : readWords ready101 oldOn101 old101_0 old101_1 = some (3,42) := by decide +kernel
theorem words101_after : readWords final101 newOn101 new101_0 new101_1 = some (42,3) := by decide +kernel
theorem reach101_ok : signal ready101 oldOn101 ready101.reach = some true ∧ signal ready101 oldOn101 ready101.assumed = some true ∧ signal final101 newOn101 final101.reach = some true ∧ signal final101 newOn101 final101.assumed = some true ∧ signal final101 newOn101 final101.falsity = some false := by decide +kernel
theorem wrong101_reject : signal final101 wrongOn101 final101.assumed = some false := by decide +kernel
theorem ordered101_publication : path publish101 ⟨1,8,32⟩ route101_0 = some new101_0 ∧ path publish101 ⟨1,8,8⟩ route101_1 = some old101_1 := by decide +kernel
def ready102 : Cut := ⟨4096, #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248], #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254], #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194,8195,8194,8195,8194,8194,8194,8194,8194,8194,8195,8195,8194,8194,8194,8194,8194], #[⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨7,2,2⟩,⟨7,2,6⟩,⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨7,2,10⟩,⟨7,2,12⟩], #[22,24,22,24,22,24,22,24,26,27,22,24,22,24,26,27], #[0,0,0,1], 8195, 8195, 8194⟩
def final102 : Cut := ⟨4096, #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248,18,19,8259,20,21,8265,8262,22,23,8273,8270,24,25,8281,8278,26,27,8289,8286,28,29,8297,8294,30,31,8305,8302,32,33,8313,8310,34,35,8321,36,37,8327,8324,38,39,8335,8332,40,41,8343,8340,42,43,8351,8348,44,45,8359,8356,46,47,8367,8364,48,49,8375,8372,8318], #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254,8195,8194,8261,8194,8195,8267,8268,8195,8194,8275,8276,8194,8195,8283,8284,8195,8194,8291,8292,8194,8195,8299,8300,8195,8194,8307,8308,8195,8194,8315,8316,8194,8195,8323,8194,8195,8329,8330,8195,8194,8337,8338,8195,8194,8345,8346,8195,8194,8353,8354,8195,8194,8361,8362,8195,8194,8369,8370,8195,8194,8377,8378,8380], #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194,8195,8194,8195,8194,8194,8194,8194,8194,8194,8195,8195,8194,8194,8194,8194,8194,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48], #[⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨7,2,2⟩,⟨7,2,6⟩,⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨7,2,10⟩,⟨7,2,12⟩,⟨1,8,48⟩,⟨1,8,24⟩,⟨7,2,16⟩,⟨7,2,12⟩,⟨1,8,48⟩,⟨1,8,56⟩,⟨7,2,20⟩,⟨7,2,12⟩], #[22,24,22,24,22,24,22,24,26,27,22,24,22,24,26,27,22,24,26,27,22,24,26,27], #[0,0,0,1], 8195, 8382, 8194⟩
def publish102 : Cut := ⟨4096, #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248,18,19,8259,20,21,8265,8262,22,23,8273,8270,24,25,8281,8278,26,27,8289,8286,28,29,8297,8294,30,31,8305,8302,32,33,8313,8310], #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254,8195,8194,8261,8194,8195,8267,8268,8195,8194,8275,8276,8194,8195,8283,8284,8195,8194,8291,8292,8194,8195,8299,8300,8195,8194,8307,8308,8195,8194,8315,8316], #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194,8195,8194,8195,8194,8194,8194,8194,8194,8194,8195,8195,8194,8194,8194,8194,8194,18,20,22,24,26,28,30,32], #[⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨7,2,2⟩,⟨7,2,6⟩,⟨1,8,16⟩,⟨1,8,24⟩,⟨1,8,32⟩,⟨1,8,40⟩,⟨7,2,10⟩,⟨7,2,12⟩,⟨1,8,48⟩,⟨1,8,24⟩,⟨7,2,16⟩,⟨7,2,12⟩], #[22,24,22,24,22,24,22,24,26,27,22,24,22,24,26,27,22,24,26,27], #[0,0,0,1], 8195, 8318, 8194⟩
def oldOn102 : List Nat := []
def newOn102 : List Nat := [10,12,14,17,18]
def wrongOn102 : List Nat := [9,10,18,20,22]
def old102_0 : Desc := ⟨1,8,16⟩
def new102_0 : Desc := ⟨1,8,48⟩
def readyRoot102_0 : Desc := ⟨7,2,14⟩
def finalRoot102_0 : Desc := ⟨7,2,22⟩
def route102_0 : List Nat := [0,0]
def loan102_0 : LoanObservation := ⟨0,0,2,1, ⟨1,8,16⟩, ⟨1,8,16⟩⟩
theorem route102_0_ok : loanRoute final102 loan102_0 = route102_0 ∧ loan102_0.slot = 0 ∧ loan102_0.writes = 1 ∧ loan102_0.saved = old102_0 ∧ loan102_0.current = old102_0 ∧ path ready102 readyRoot102_0 route102_0 = some old102_0 ∧ path final102 finalRoot102_0 route102_0 = some new102_0 := by decide +kernel
theorem fact102_0_ok : signal final102 newOn102 8195 = some true ∧ signal final102 newOn102 8195 = some true ∧ signal final102 newOn102 8318 = some true := by decide +kernel
theorem fact102_0_wrong : signal final102 wrongOn102 8318 = some false := by decide +kernel
def old102_1 : Desc := ⟨1,8,24⟩
def new102_1 : Desc := ⟨1,8,56⟩
def readyRoot102_1 : Desc := ⟨7,2,14⟩
def finalRoot102_1 : Desc := ⟨7,2,22⟩
def route102_1 : List Nat := [0,1]
def loan102_1 : LoanObservation := ⟨0,2,2,1, ⟨1,8,24⟩, ⟨1,8,24⟩⟩
theorem route102_1_ok : loanRoute final102 loan102_1 = route102_1 ∧ loan102_1.slot = 0 ∧ loan102_1.writes = 1 ∧ loan102_1.saved = old102_1 ∧ loan102_1.current = old102_1 ∧ path ready102 readyRoot102_1 route102_1 = some old102_1 ∧ path final102 finalRoot102_1 route102_1 = some new102_1 := by decide +kernel
theorem fact102_1_ok : signal final102 newOn102 8195 = some true ∧ signal final102 newOn102 8195 = some true ∧ signal final102 newOn102 8380 = some true := by decide +kernel
theorem fact102_1_wrong : signal final102 wrongOn102 8380 = some false := by decide +kernel
def selectedFormals102 : List (Nat × Nat × Nat) := [(2, 22, 1),(3, 24, 1)]
def entryFormals102 : List (Nat × Nat × Nat) := []
theorem words102_before : readWords ready102 oldOn102 old102_0 old102_1 = some (3,42) := by decide +kernel
theorem words102_after : readWords final102 newOn102 new102_0 new102_1 = some (42,3) := by decide +kernel
theorem reach102_ok : signal ready102 oldOn102 ready102.reach = some true ∧ signal ready102 oldOn102 ready102.assumed = some true ∧ signal final102 newOn102 final102.reach = some true ∧ signal final102 newOn102 final102.assumed = some true ∧ signal final102 newOn102 final102.falsity = some false := by decide +kernel
theorem wrong102_reject : signal final102 wrongOn102 final102.assumed = some false := by decide +kernel
theorem ordered102_publication : path publish102 ⟨7,2,18⟩ route102_0 = some new102_0 ∧ path publish102 ⟨7,2,18⟩ route102_1 = some old102_1 := by decide +kernel
def ready103 : Cut := ⟨4096, #[2,19,18,8197,21,20,8203,8200,23,22,8211,8208,25,24,8219,8216,27,26,8227,8224,29,28,8235,8232,31,30,8243,8240,33,32,8251,8248,3,2,8259,5,4,8265,8262,7,6,8273,8270,9,8,8281,8278,11,10,8289,8286,13,12,8297,8294,15,14,8305,8302,17,16,8313,8310], #[3,34,35,8199,36,37,8205,8206,38,39,8213,8214,40,41,8221,8222,42,43,8229,8230,44,45,8237,8238,46,47,8245,8246,48,49,8253,8254,50,51,8261,52,53,8267,8268,54,55,8275,8276,56,57,8283,8284,58,59,8291,8292,60,61,8299,8300,62,63,8307,8308,64,65,8315,8316], #[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64], #[], #[], #[], 8195, 8195, 8194⟩
def final103 : Cut := ⟨4096, #[2,19,18,8197,21,20,8203,8200,23,22,8211,8208,25,24,8219,8216,27,26,8227,8224,29,28,8235,8232,31,30,8243,8240,33,32,8251,8248,3,2,8259,5,4,8265,8262,7,6,8273,8270,9,8,8281,8278,11,10,8289,8286,13,12,8297,8294,15,14,8305,8302,17,16,8313,8310,19,18,8321,21,20,8327,8324,23,22,8335,8332,25,24,8343,8340,27,26,8351,8348,29,28,8359,8356,31,30,8367,8364,33,32,8375,8372,3,2,8383,5,4,8389,8386,7,6,8397,8394,9,8,8405,8402,11,10,8413,8410,13,12,8421,8418,15,14,8429,8426,17,16,8437,8434,8380], #[3,34,35,8199,36,37,8205,8206,38,39,8213,8214,40,41,8221,8222,42,43,8229,8230,44,45,8237,8238,46,47,8245,8246,48,49,8253,8254,50,51,8261,52,53,8267,8268,54,55,8275,8276,56,57,8283,8284,58,59,8291,8292,60,61,8299,8300,62,63,8307,8308,64,65,8315,8316,66,67,8323,68,69,8329,8330,70,71,8337,8338,72,73,8345,8346,74,75,8353,8354,76,77,8361,8362,78,79,8369,8370,80,81,8377,8378,82,83,8385,84,85,8391,8392,86,87,8399,8400,88,89,8407,8408,90,91,8415,8416,92,93,8423,8424,94,95,8431,8432,96,97,8439,8440,8442], #[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96], #[], #[], #[], 8195, 8444, 8194⟩
def publish103 : Cut := ⟨4096, #[2,19,18,8197,21,20,8203,8200,23,22,8211,8208,25,24,8219,8216,27,26,8227,8224,29,28,8235,8232,31,30,8243,8240,33,32,8251,8248,3,2,8259,5,4,8265,8262,7,6,8273,8270,9,8,8281,8278,11,10,8289,8286,13,12,8297,8294,15,14,8305,8302,17,16,8313,8310,19,18,8321,21,20,8327,8324,23,22,8335,8332,25,24,8343,8340,27,26,8351,8348,29,28,8359,8356,31,30,8367,8364,33,32,8375,8372], #[3,34,35,8199,36,37,8205,8206,38,39,8213,8214,40,41,8221,8222,42,43,8229,8230,44,45,8237,8238,46,47,8245,8246,48,49,8253,8254,50,51,8261,52,53,8267,8268,54,55,8275,8276,56,57,8283,8284,58,59,8291,8292,60,61,8299,8300,62,63,8307,8308,64,65,8315,8316,66,67,8323,68,69,8329,8330,70,71,8337,8338,72,73,8345,8346,74,75,8353,8354,76,77,8361,8362,78,79,8369,8370,80,81,8377,8378], #[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80], #[], #[], #[], 8195, 8380, 8194⟩
def oldOn103 : List Nat := [1,2,10,12,14]
def newOn103 : List Nat := [1,2,10,12,14,34,36,38,41,42]
def wrongOn103 : List Nat := [1,2,10,12,14,33,34,42,44,46]
def old103_0 : Desc := ⟨1,8,0⟩
def new103_0 : Desc := ⟨1,8,32⟩
def readyRoot103_0 : Desc := ⟨1,8,0⟩
def finalRoot103_0 : Desc := ⟨1,8,32⟩
def route103_0 : List Nat := []
def loan103_0 : LoanObservation := ⟨0,0,0,1, ⟨1,8,0⟩, ⟨1,8,0⟩⟩
theorem route103_0_ok : loanRoute final103 loan103_0 = route103_0 ∧ loan103_0.slot = 0 ∧ loan103_0.writes = 1 ∧ loan103_0.saved = old103_0 ∧ loan103_0.current = old103_0 ∧ path ready103 readyRoot103_0 route103_0 = some old103_0 ∧ path final103 finalRoot103_0 route103_0 = some new103_0 := by decide +kernel
theorem fact103_0_ok : signal final103 newOn103 8195 = some true ∧ signal final103 newOn103 8195 = some true ∧ signal final103 newOn103 8380 = some true := by decide +kernel
theorem fact103_0_wrong : signal final103 wrongOn103 8380 = some false := by decide +kernel
def old103_1 : Desc := ⟨1,8,8⟩
def new103_1 : Desc := ⟨1,8,40⟩
def readyRoot103_1 : Desc := ⟨1,8,8⟩
def finalRoot103_1 : Desc := ⟨1,8,40⟩
def route103_1 : List Nat := []
def loan103_1 : LoanObservation := ⟨1,0,0,1, ⟨1,8,8⟩, ⟨1,8,8⟩⟩
theorem route103_1_ok : loanRoute final103 loan103_1 = route103_1 ∧ loan103_1.slot = 1 ∧ loan103_1.writes = 1 ∧ loan103_1.saved = old103_1 ∧ loan103_1.current = old103_1 ∧ path ready103 readyRoot103_1 route103_1 = some old103_1 ∧ path final103 finalRoot103_1 route103_1 = some new103_1 := by decide +kernel
theorem fact103_1_ok : signal final103 newOn103 8195 = some true ∧ signal final103 newOn103 8195 = some true ∧ signal final103 newOn103 8442 = some true := by decide +kernel
theorem fact103_1_wrong : signal final103 wrongOn103 8442 = some false := by decide +kernel
def selectedFormals103 : List (Nat × Nat × Nat) := [(0, 22, 1),(1, 24, 1)]
def entryFormals103 : List (Nat × Nat × Nat) := [(2, 22, 1),(3, 24, 1)]
theorem entry103_0_ok : (Desc.mk 1 8 0) = old103_0 ∧ (Desc.mk 1 8 0) = old103_0 := by decide +kernel
theorem entry103_1_ok : (Desc.mk 1 8 8) = old103_1 ∧ (Desc.mk 1 8 8) = old103_1 := by decide +kernel
theorem words103_before : readWords ready103 oldOn103 old103_0 old103_1 = some (3,42) := by decide +kernel
theorem words103_after : readWords final103 newOn103 new103_0 new103_1 = some (42,3) := by decide +kernel
theorem reach103_ok : signal ready103 oldOn103 ready103.reach = some true ∧ signal ready103 oldOn103 ready103.assumed = some true ∧ signal final103 newOn103 final103.reach = some true ∧ signal final103 newOn103 final103.assumed = some true ∧ signal final103 newOn103 final103.falsity = some false := by decide +kernel
theorem wrong103_reject : signal final103 wrongOn103 final103.assumed = some false := by decide +kernel
theorem ordered103_publication : path publish103 ⟨1,8,32⟩ route103_0 = some new103_0 ∧ path publish103 ⟨1,8,8⟩ route103_1 = some old103_1 := by decide +kernel
theorem formals100_101 : selectedFormals100 = entryFormals101 := by decide +kernel
theorem passedBits100_101_0 : readBits ready100 oldOn100 old100_0 = readBits ready101 oldOn101 old101_0 ∧ readBits final100 newOn100 new100_0 = readBits final101 newOn101 new101_0 := by decide +kernel
theorem passedBits100_101_1 : readBits ready100 oldOn100 old100_1 = readBits ready101 oldOn101 old101_1 ∧ readBits final100 newOn100 new100_1 = readBits final101 newOn101 new101_1 := by decide +kernel
theorem formals102_103 : selectedFormals102 = entryFormals103 := by decide +kernel
theorem passedBits102_103_0 : readBits ready102 oldOn102 old102_0 = readBits ready103 oldOn103 old103_0 ∧ readBits final102 newOn102 new102_0 = readBits final103 newOn103 new103_0 := by decide +kernel
theorem passedBits102_103_1 : readBits ready102 oldOn102 old102_1 = readBits ready103 oldOn103 old103_1 ∧ readBits final102 newOn102 new102_1 = readBits final103 newOn103 new103_1 := by decide +kernel
theorem nested_untouched_right : path ready102 readyRoot102_0 [1] = some ⟨7,2,12⟩ ∧ path final102 finalRoot102_0 [1] = some ⟨7,2,12⟩ ∧ path final102 finalRoot102_0 [1,0] = some ⟨1,8,32⟩ ∧ path final102 finalRoot102_0 [1,1] = some ⟨1,8,40⟩ ∧ readWords final102 newOn102 ⟨1,8,32⟩ ⟨1,8,40⟩ = some (5,6) := by decide +kernel
def duplicate104Decision : Nat := 2
def duplicate104Module : Nat := 2
def duplicate104Tags : List Nat := [30,1,2,2,3,10,40]
theorem duplicate104_refuses : duplicate104Decision != 1 ∧ duplicate104Module != 1 ∧ duplicate104Tags.count 10 = 1 ∧ duplicate104Tags.count 40 = 1 ∧ duplicate104Tags.count 5 = 0 := by decide +kernel
#print axioms route100_0_ok
#print axioms fact100_0_ok
#print axioms fact100_0_wrong
#print axioms route100_1_ok
#print axioms fact100_1_ok
#print axioms fact100_1_wrong
#print axioms words100_before
#print axioms words100_after
#print axioms reach100_ok
#print axioms wrong100_reject
#print axioms ordered100_publication
#print axioms route101_0_ok
#print axioms fact101_0_ok
#print axioms fact101_0_wrong
#print axioms route101_1_ok
#print axioms fact101_1_ok
#print axioms fact101_1_wrong
#print axioms entry101_0_ok
#print axioms entry101_1_ok
#print axioms words101_before
#print axioms words101_after
#print axioms reach101_ok
#print axioms wrong101_reject
#print axioms ordered101_publication
#print axioms route102_0_ok
#print axioms fact102_0_ok
#print axioms fact102_0_wrong
#print axioms route102_1_ok
#print axioms fact102_1_ok
#print axioms fact102_1_wrong
#print axioms words102_before
#print axioms words102_after
#print axioms reach102_ok
#print axioms wrong102_reject
#print axioms ordered102_publication
#print axioms route103_0_ok
#print axioms fact103_0_ok
#print axioms fact103_0_wrong
#print axioms route103_1_ok
#print axioms fact103_1_ok
#print axioms fact103_1_wrong
#print axioms entry103_0_ok
#print axioms entry103_1_ok
#print axioms words103_before
#print axioms words103_after
#print axioms reach103_ok
#print axioms wrong103_reject
#print axioms ordered103_publication
#print axioms formals100_101
#print axioms passedBits100_101_0
#print axioms passedBits100_101_1
#print axioms formals102_103
#print axioms passedBits102_103_0
#print axioms passedBits102_103_1
#print axioms nested_untouched_right
#print axioms duplicate104_refuses
end Vesper.NestedRelay
