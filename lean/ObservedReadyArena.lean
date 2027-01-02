import Std

namespace Vesper.Item7.ObservedReadyArena
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

-- Finite trace certificate for actual c10/c11. Original source_proof
-- and native trace provenance are documented separately. The decoded
-- arrays below are identical in both independent captured fixtures.
-- Native arena has 4096 reserved input variables and 95 final gates.
-- These are the exact actual wire literal ids and actual operand arrays,
-- not constructed equality constraints. The old words are constant wire
-- segments; the two actual fresh return segments are inputs 9..16,17..24.
def readyLeft : Array Nat := #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248]
def readyRight : Array Nat := #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254]
def readyWires : Array Nat := #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194]
def finalLeft : Array Nat := #[2,2,3,8197,4,5,8203,8200,6,7,8211,8208,8,9,8219,8216,10,11,8227,8224,12,13,8235,8232,14,15,8243,8240,16,17,8251,8248,18,19,8259,20,21,8265,8262,22,23,8273,8270,24,25,8281,8278,26,27,8289,8286,28,29,8297,8294,30,31,8305,8302,32,33,8313,8310,34,35,8321,36,37,8327,8324,38,39,8335,8332,40,41,8343,8340,42,43,8351,8348,44,45,8359,8356,46,47,8367,8364,48,49,8375,8372,8318]
def finalRight : Array Nat := #[3,8195,8194,8199,8194,8195,8205,8206,8195,8194,8213,8214,8194,8195,8221,8222,8195,8194,8229,8230,8194,8195,8237,8238,8195,8194,8245,8246,8195,8194,8253,8254,8195,8194,8261,8194,8195,8267,8268,8195,8194,8275,8276,8194,8195,8283,8284,8195,8194,8291,8292,8194,8195,8299,8300,8195,8194,8307,8308,8195,8194,8315,8316,8194,8195,8323,8194,8195,8329,8330,8195,8194,8337,8338,8195,8194,8345,8346,8195,8194,8353,8354,8195,8194,8361,8362,8195,8194,8369,8370,8195,8194,8377,8378,8380]
def finalWires : Array Nat := #[2,4,6,8,10,12,14,16,8194,8195,8194,8195,8194,8195,8194,8194,8195,8195,8194,8194,8194,8194,8194,8194,8194,8195,8194,8195,8194,8195,8194,8194,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48]
def inputs : Nat := 4096

def freshAssignment (left right : Nat) (i : Nat) : Bool :=
  if 9≤i ∧ i<17 then left.testBit (i-9)
  else if 17≤i ∧ i<25 then right.testBit (i-17)
  else false

def literal (assign : Nat→Bool) (values : Array Bool) (lit : Nat) : Bool :=
  let i:=lit/2
  let v:=if i≤inputs then assign i else values.getD (i-inputs-1) false
  v != (lit%2==1)

def evalGates (assign : Nat→Bool) : Array Bool :=
  (List.range finalLeft.size).foldl
    (fun values i => values.push
      (literal assign values (finalLeft.getD i 0) &&
       literal assign values (finalRight.getD i 0))) #[]

def gateTruth (left right : Nat) (lit : Nat) : Bool :=
  literal (freshAssignment left right) (evalGates (freshAssignment left right)) lit

def wireAt (left right offset bit : Nat) : Bool :=
  gateTruth left right (finalWires.getD (offset+bit) 0)

def wordAt (left right offset width : Nat) : Nat :=
  (List.range width).foldl
    (fun n bit=>n + if wireAt left right offset bit then 2^bit else 0) 0

-- Bounded concrete sanity, including every actual operand and gate.
-- Finite Boolean replay is not an arbitrary solver correspondence theorem.
def arenaValid (left right : Nat) : Bool :=
  let assign:=freshAssignment left right
  let values:=evalGates assign
  finalLeft.size==finalRight.size &&
  (List.range finalLeft.size).all (fun i =>
    let l:=finalLeft.getD i 0
    let r:=finalRight.getD i 0
    let k:=inputs+i+1
    decide (2≤l ∧ 2≤r ∧ l/2<k ∧ r/2<k) &&
    (literal assign values (2*k) ==
       (literal assign values l && literal assign values r)))

theorem captured_prefix :
    readyLeft.toList=finalLeft.toList.take 32 ∧
    readyRight.toList=finalRight.toList.take 32 ∧
    readyWires.toList=finalWires.toList.take 32 := by decide +kernel

theorem captured_arena_valid : arenaValid 42 3=true := by decide +kernel

theorem captured_truth :
    gateTruth 42 3 8194=false ∧ gateTruth 42 3 8195=true ∧
    gateTruth 42 3 8318=true ∧ gateTruth 42 3 8380=true ∧
    gateTruth 42 3 8382=true := by decide +kernel

theorem unswapped_refused :
    gateTruth 3 42 8318=false ∧ gateTruth 3 42 8380=false ∧
    gateTruth 3 42 8382=false := by decide +kernel

theorem captured_words :
    wordAt 42 3 16 8=3 ∧ wordAt 42 3 24 8=42 ∧
    wordAt 42 3 32 8=42 ∧ wordAt 42 3 40 8=3 := by decide +kernel


#print axioms captured_prefix
#print axioms captured_arena_valid
#print axioms captured_truth
#print axioms unswapped_refused
#print axioms captured_words
end Vesper.Item7.ObservedReadyArena
