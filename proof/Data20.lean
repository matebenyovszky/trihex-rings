import Cert19
namespace D20
abbrev Z := Int × Int
abbrev Pose := Nat × Z
abbrev Patch := List Pose × List Pose
def allP (l : Patch) : List Pose := l.1 ++ l.2
def W : List Z := [(-1,0),(-1,1),(-1,2),(0,-1),(0,0),(0,1),(0,2),(1,-1),(1,0),(1,1),(2,-1),(2,0)]
def dir (g : Nat) : Z := match g % 6 with
  | 0 => (1,0) | 1 => (0,1) | 2 => (-1,1) | 3 => (-1,0) | 4 => (0,-1) | _ => (1,-1)
def e (g : Nat) := dir (g + (if g%12 < 6 then 0 else 1))
def f (g : Nat) := dir (g + (if g%12 < 6 then 1 else 0))
def mul (g : Nat) (z : Z) : Z :=
  ((e g).1*z.1+(f g).1*z.2,(e g).2*z.1+(f g).2*z.2)
def mv (p : Pose) (z : Z) : Z :=
  (p.2.1+(mul p.1 z).1,p.2.2+(mul p.1 z).2)
abbrev Frame := Z × Z × Z
def frame (p : Pose) : Frame := (p.2,e p.1,f p.1)
def comp (p q : Pose) : Frame :=
  (mv p q.2,mul p.1 (e q.1),mul p.1 (f q.1))
def col (i : Nat) : Pose := (i/12,W[i%12]?.getD (0,0))
def phase (z : Z) : Int := (z.1-z.2)%3
def delta (a b : Z) : Z := (b.1-a.1,b.2-a.2)
def nbr (a b : Z) : Bool :=
  [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)].contains (delta a b)
def tree : List Z → Bool
  | [] => false
  | [_] => true
  | x::y::xs => (y::xs).any (nbr x) && tree (y::xs)
def protect (l : Patch) (C : List Z) : Bool :=
  tree C && l.2.all (fun p => W.all (fun w => !C.contains (mv p w))) &&
  W.all (fun w => (allP l).any (fun p => C.contains (mv p w)))
def row (l : Patch) (C : List Z) (r : List Nat) (z : Pose) : Bool :=
  C.contains z.2 && (allP l).all (fun p =>
    !(W.any fun w => mv p w == z.2) || r.any (fun j => comp p (col j) == frame z))
def clash (l : Patch) (c : Nat × Nat) (n : Nat) : Bool :=
  let P := (allP l).toArray
  match P[n/64]?,P[n%64]? with
  | some p,some q => p != q && comp p (col c.1) == comp q (col c.2)
  | _,_ => false
def witness {α β : Type} (R : List α) (L : List β) (g : α → β → Bool) :=
  R.length == L.length && (R.zip L).all (fun x => g x.1 x.2)
theorem extract {α β : Type} {R : List α} {L : List β} {g : α → β → Bool}
    (h : witness R L g = true) : ∀ a ∈ R, ∃ b, g a b = true := by
  induction R generalizing L with
  | nil => simp
  | cons a r ih =>
    cases L with
    | nil => simp [witness] at h
    | cons b l =>
      simp [witness] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,h.2.1⟩
      · exact ih (L:=l) (by simp [witness,h.1]; exact h.2.2) x hx

structure Rec where
  patch : Patch
  C : List Z
  hits : List Pose
  conflicts : List Nat
def ok (t : Cert19.Table) (r : Rec) : Bool :=
  protect r.patch r.C &&
  witness t.rows r.hits (row r.patch r.C) &&
  witness t.clashes r.conflicts (clash r.patch)
def phaseOK (t : Cert19.Table) : Bool :=
  ([0,1,2] : List Int).all (fun k => t.phases.any (fun r =>
    r.all (fun j => (col j).1 == 0 && phase (col j).2 == k) &&
    W.all (fun w => !(phase w == k) || r.any (fun j => col j == (0,w)))))
def parsePose (s : String) : Option Pose := do
  let [g,x,y] ← (s.splitOn ",").mapM String.toInt? | none
  return (g.toNat,x,y)
def parseList (s : String) := (s.splitOn " ").mapM parsePose
def readRec (s : String) : Option Rec := do
  let [a,b,c,h,f] := s.splitOn ";" | none
  let v ← parseList c
  return ⟨(← parseList a, ← parseList b),v.map Prod.snd,← parseList h,← (f.splitOn " ").mapM String.toNat?⟩
def records (s : String) := ((s.splitOn "\n").filter (· != "")).mapM readRec
def passes (s w : String) (n : Nat) : Bool :=
  match Cert19.read s, records w with
  | some t,some rs => rs.length == n && phaseOK t && rs.all (ok t)
  | _,_ => false
def applied (s w : String) (n : Nat) := ∃ t rs,
  Cert19.read s = some t ∧ records w = some rs ∧ rs.length = n ∧ phaseOK t = true ∧
  Cert19.conclusion t ∧ ∀ r ∈ rs, ok t r = true
theorem join {s w p : String} {n : Nat} (a : passes s w n = true)
    (b : Cert19.valid s p = true) : applied s w n := by
  obtain ⟨t,ht,con⟩ := Cert19.checked s p b
  unfold passes at a
  rw [ht] at a
  cases h : records w with
  | none => simp [h] at a
  | some rs =>
    simp [h] at a
    exact ⟨t,rs,ht,h,a.1.1,a.1.2,con,a.2⟩
end D20
