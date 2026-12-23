import ConLecheX86.Prove.Store.BvarView
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.F9.FlushIface
import X86WP.Loop.Tactic

open Kraken.X64

open ConLecheX86.Model X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.Cap16.BvarSweep

variable {st : Store} {b : BvarImg} {scr i : Nat}

/-! ## The pure model of the sweep -/

/-- **Step 0 on the table's image**: every cell whose handle is at or above the scratch base becomes `0`. -/
def sweepScr (b : BvarImg) (scr : Nat) : BvarImg :=
  { b with slots := b.slots.map (fun w => if scr ≤ w.toNat then 0#32 else w) }

private theorem getD_map (f : BitVec 32 → BitVec 32) (hf : f 0 = 0) :
    ∀ (l : List (BitVec 32)) (i : Nat), (l.map f).getD i 0 = f (l.getD i 0)
  | [], _ => by simpa using hf.symm
  | _ :: _, 0 => by simp
  | _ :: as, i + 1 => by simpa using getD_map f hf as i

/-- The raw cell `i` after the sweep (the `BitVec` form the next lemma reads as a handle). -/
theorem slots_sweepScr (b : BvarImg) (scr i : Nat) :
    (sweepScr b scr).slots.getD i 0
      = if scr ≤ (b.slots.getD i 0).toNat then 0#32 else b.slots.getD i 0 :=
  getD_map _ (by simp) b.slots i

/-- The cell `i` after the sweep: `0` where it named the scratch tier, unchanged otherwise. -/
theorem slot_sweepScr (b : BvarImg) (scr i : Nat) :
    BvarImg.slot (sweepScr b scr) i = if scr ≤ BvarImg.slot b i then 0 else BvarImg.slot b i := by
  unfold BvarImg.slot
  rw [slots_sweepScr]
  by_cases h : scr ≤ (b.slots.getD i 0).toNat
  · rw [if_pos h, if_pos h]
    simp
  · rw [if_neg h, if_neg h]

/-- The table keeps its length (the sweep writes cells, never resizes). -/
theorem sweepScr_len (b : BvarImg) (scr : Nat) :
    (sweepScr b scr).slots.length = b.slots.length := by
  simp [sweepScr]

/-- The sweep does not move the table. -/
theorem sweepScr_base (b : BvarImg) (scr : Nat) : (sweepScr b scr).base = b.base := rfl

/-- **H1, the point of step 0**: after it no cell names a node of the scratch tier. -/
theorem no_scratch (b : BvarImg) (scr i : Nat) :
    BvarImg.slot (sweepScr b scr) i = 0 ∨ BvarImg.slot (sweepScr b scr) i < scr := by
  rw [slot_sweepScr]
  by_cases h : scr ≤ BvarImg.slot b i
  · exact Or.inl (by simp [h])
  · refine Or.inr ?_
    rw [if_neg h]
    omega

/-! ## The invariant the rest of the flush runs under -/

/-- **What the swept table stands for.** `BvarOK`'s `complete` field cannot survive step 0 (a scratch `bvar i`
node is still in the store and its cell is now `0`), so this is the weakened form: sound as before, complete
for the handles below the scratch base, and no scratch handle anywhere. -/
structure BvarOKBelow (st : Store) (b : BvarImg) (scr : Nat) : Prop where
  /-- the table still has its 65,536 cells -/
  len : b.slots.length = 65536
  /-- a nonzero cell `i` still names the node `bvar i` -/
  sound : ∀ i, i < 65536 → BvarImg.slot b i ≠ 0 →
    st.node? (BvarImg.slot b i) = some (.e (.bvar i))
  /-- every PERSISTENT `bvar i` node of the store is in cell `i` -/
  complete : ∀ (h i : Nat), st.node? h = some (.e (.bvar i)) → h < scr → BvarImg.slot b i = h
  persistent : ∀ i, BvarImg.slot b i ≠ 0 → BvarImg.slot b i < scr

theorem bvarOKBelow_of_sweep (hb : BvarOK st b) (scr : Nat) :
    BvarOKBelow st (sweepScr b scr) scr := by
  refine ⟨by rw [sweepScr_len]; exact hb.len, ?_, ?_, ?_⟩
  · intro i hi hs
    rw [slot_sweepScr] at hs ⊢
    by_cases h : scr ≤ BvarImg.slot b i
    · simp [h] at hs
    · rw [if_neg h] at hs ⊢
      exact hb.sound i hi hs
  · intro h i hn hlt
    have hc := hb.complete h i hn
    rw [slot_sweepScr, hc]
    simp [Nat.not_le.mpr hlt]
  · intro i hs
    rcases no_scratch b scr i with h | h
    · exact absurd h hs
    · exact h

variable [XHost]

section Code

open Kraken.X64.Parser

/-- `cap_bvar_sweep`'s entry block: the table's base, the scratch base, the counter. -/
def b0 : Program := ⸨prog|
cap_bvar_sweep:
  movq 384(%r14), %r8
  movq 2048(%r14), %r9
  xorl %ecx, %ecx⸩

/-- The loop head: read entry `i`, keep it when it is below the scratch base, else zero it. -/
def b1 : Program := ⸨prog|
cap_bvar_sweep__loop:
  movl (%r8,%rcx,4), %eax
  cmpq %r9, %rax
  jb cap_bvar_sweep__next
  movl $0, (%r8,%rcx,4)⸩

/-- The step: next entry, and out after `BVAR_LIMIT` of them. -/
def b2 : Program := ⸨prog|
cap_bvar_sweep__next:
  addq $1, %rcx
  cmpq $65536, %rcx
  jne cap_bvar_sweep__loop
  retq⸩

/-- The whole function. -/
def code : Program := b0 ++ b1 ++ b2

end Code

/-! ## The partial sweep: the table while the loop is at entry `i` -/

/-- The table's image at the loop head with counter `i`: the first `i` entries swept, the rest as they were. -/
def sweepUpto (b : BvarImg) (scr i : Nat) : BvarImg :=
  { b with slots := (b.slots.take i).map (fun w => if scr ≤ w.toNat then 0#32 else w) ++ b.slots.drop i }

/-- The loop's entry state: nothing swept yet. -/
theorem sweepUpto_zero (b : BvarImg) (scr : Nat) : sweepUpto b scr 0 = b := by
  simp [sweepUpto]

/-- The loop's exit state: `BVAR_LIMIT` entries swept is the whole sweep. -/
theorem sweepUpto_all (b : BvarImg) (scr i : Nat) (h : b.slots.length ≤ i) :
    sweepUpto b scr i = sweepScr b scr := by
  simp [sweepUpto, sweepScr, List.take_of_length_le h, List.drop_eq_nil_of_le h]

/-- The table keeps its length at every stage. -/
theorem sweepUpto_len (b : BvarImg) (scr i : Nat) :
    (sweepUpto b scr i).slots.length = b.slots.length := by
  simp [sweepUpto]
  omega

/-- The stage image, split where the loop stands: swept prefix, then the entries from `i` on. -/
theorem sweepUpto_split (b : BvarImg) (scr i : Nat) :
    (sweepUpto b scr i).slots
      = (b.slots.take i).map (fun w => if scr ≤ w.toNat then 0#32 else w) ++ b.slots.drop i := rfl

/-- The tail at `i` begins with entry `i` itself: what one iteration reads and writes. -/
theorem getD_eq_getElem (b : BvarImg) (i : Nat) (h : i < b.slots.length) :
    b.slots.getD i 0#32 = b.slots[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem drop_cons (b : BvarImg) (i : Nat) (h : i < b.slots.length) :
    b.slots.drop i = b.slots.getD i 0#32 :: b.slots.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h, getD_eq_getElem b i h]

/-- The index arithmetic of the addressing mode `(%r8,%rcx,4)`. -/
theorem idx4 {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (r * 4#64).toNat / 4 = r.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-- Two images agree when the base and the cells do (the table is only those two). -/
private theorem img_ext {b c : BvarImg} (hb : b.base = c.base) (hs : b.slots = c.slots) : b = c := by
  cases b; cases c; simp_all

/-- One iteration, written out: the stage after it is the stage before it with entry `i` decided. -/
theorem sweepUpto_succ_split (b : BvarImg) (scr i : Nat) (h : i < b.slots.length) :
    (sweepUpto b scr (i + 1)).slots
      = (b.slots.take i).map (fun w => if scr ≤ w.toNat then 0#32 else w)
        ++ (if scr ≤ (b.slots.getD i 0#32).toNat then 0#32 else b.slots.getD i 0#32)
            :: b.slots.drop (i + 1) := by
  rw [sweepUpto_split, List.take_succ, List.getElem?_eq_getElem h, List.map_append,
    getD_eq_getElem b i h]
  simp

/-- **The iteration that keeps its entry** (`jb`, the handle is below the scratch base): the table does not
change, so the loop head's own image serves at the next head. -/
theorem sweepUpto_keep (b : BvarImg) (scr i : Nat) (h : i < b.slots.length)
    (hlt : ¬ scr ≤ (b.slots.getD i 0#32).toNat) :
    sweepUpto b scr (i + 1) = sweepUpto b scr i :=
  img_ext rfl (by
    rw [sweepUpto_succ_split b scr i h, sweepUpto_split, drop_cons b i h, if_neg hlt])

/-- **The iteration that zeroes its entry** (`movl $0`): the table is the loop head's image with cell `i` set
to `0`, which is exactly what the store rule leaves behind. -/
theorem sweepUpto_zeroed (b : BvarImg) (scr i : Nat) (h : i < b.slots.length)
    (hge : scr ≤ (b.slots.getD i 0#32).toNat) :
    sweepUpto b scr (i + 1) = BvarImg.put (sweepUpto b scr i) i 0 :=
  img_ext rfl (by
    have hlen : ((b.slots.take i).map (fun w => if scr ≤ w.toNat then 0#32 else w)).length = i := by
      simp; omega
    rw [sweepUpto_succ_split b scr i h, if_pos hge, BvarImg.put, sweepUpto_split, drop_cons b i h,
      List.set_append, hlen]
    simp)

/-- **The cell the loop is about to read is untouched**: the sweep has decided the cells below `i` only, so
entry `i` of the stage image is entry `i` of the table at entry. -/
private theorem getD_take_drop (f : BitVec 32 → BitVec 32) :
    ∀ (l : List (BitVec 32)) (i : Nat), i < l.length →
      ((l.take i).map f ++ l.drop i).getD i 0#32 = l.getD i 0#32
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => by simp
  | _ :: as, i + 1, h => by
      have h' : i < as.length := by simpa using h
      simpa using getD_take_drop f as i h'

theorem stage_getD_self (b : BvarImg) (scr i : Nat) (h : i < b.slots.length) :
    (sweepUpto b scr i).slots.getD i 0#32 = b.slots.getD i 0#32 := by
  rw [sweepUpto_split]; exact getD_take_drop _ b.slots i h

/-- The sweep never moves the table. -/
theorem sweepUpto_base (b : BvarImg) (scr i : Nat) : (sweepUpto b scr i).base = b.base := rfl

section Part

open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells)
open ConLecheX86.Prove.F9.Flush (FlushI StageV partC CellsT)

variable {I : Iface}

structure BvarView (I : Iface) where
  /-- the model state's store (the table stands for its bvar nodes) -/
  store : I.P.St → ConLecheX86.Model.Store
  /-- the table's image in a laid-out state -/
  bv : BitVec 64 → BitVec 64 → I.P.St → I.G → BvarImg
  /-- the first handle of the scratch tier, the word at `S + 2048` -/
  scr : BitVec 64 → BitVec 64 → I.P.St → I.G → BitVec 64
  /-- the rest of the view -/
  VR : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  v_bvar : ∀ S B s g, I.V S B s g =
    (BvarCells S (bv S B s g) ∗ ((S + 2048#64) ↦₆₄ scr S B s g) ∗ VR S B s g)
  ok : ∀ S B s g, I.Inv s g → BvarOK (store s) (bv S B s g)

def M1 (F : FlushI I) (W : BvarView I) : StageV I := fun S B d s g =>
  ⌜F.Tiled s g⌝ ∗ ⌜I.Inv s g⌝ ∗ ⌜BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat)
      (W.scr S B s g).toNat⌝ ∗
    (DeclCells S d ∗ BvarCells S (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∗
      ((S + 2048#64) ↦₆₄ W.scr S B s g) ∗ W.VR S B s g)

/-- **The model step of part 1 is the identity**: step 0 writes table cells only -- no node, no arena word, no
other state word -- so the model state and the layout ghost are unchanged and the whole change is in the view. -/
def sweepStep (_W : BvarView I) : I.P.St → I.G → I.P.St → I.G → Prop :=
  fun s g s' g' => s' = s ∧ g' = g

/-- **The pure conjunct of `M1` is discharged** by the sweep's own theorem, at every state and layout. -/
theorem bvarOKBelow_M1 (W : BvarView I) (S B : BitVec 64) (s : I.P.St) (g : I.G) (hinv : I.Inv s g) :
    BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat)
      (W.scr S B s g).toNat :=
  bvarOKBelow_of_sweep (W.ok S B s g hinv) _

def CapBvarSweepClaim [X86WP.XHost] (F : FlushI I) (W : BvarView I) : Prop :=
  (partC I (CellsT I F) (M1 F W) (sweepStep W)).Meets 0 (Kraken.Labels.label! "cap_bvar_sweep")

end Part

section Cuts

open Kraken.X64.Parser
open X86WP.Loop
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs StageV partC CellsT)

variable [XHost] {I : Iface}

theorem stage_post {V : StageV I} {S B : BitVec 64} {d : DeclImg} {σ : I.P.St} {g : I.G} {T : SepProp}
    {φ : I.P.St × I.G → Prop} (h : φ (σ, g)) :
    V S B d σ g ∗ T ⊢ ∃∗ p : I.P.St × I.G, ⌜φ p⌝ ∗ (V S B d p.1 p.2 ∗ T) :=
  fun m hm => ⟨(σ, g), SepProp.pure_intro h m hm⟩

/-- The heads of the proof: the entry, the loop head with `i` entries done, the step head with `i` done. -/
inductive Cut | entry | loop (i : Nat) | next (i : Nat)

/-- **The loop invariant's register half**: the table's base in `r8`, the scratch base in `r9`,
the counter in `rcx`, and the frame as the System V contract leaves it. -/
def LoopRegs (W : BvarView I) (x : LArgs I) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.r8.toBitVec = (W.bv x.S x.B x.s x.g).base ∧
    s.regs.r9.toBitVec = W.scr x.S x.B x.s x.g ∧
    s.regs.rcx.toBitVec = BitVec.ofNat 64 i ∧ i < 65536

/-- The table's image at the loop head with `i` entries done. -/
def stageImg (W : BvarView I) (x : LArgs I) (i : Nat) : BvarImg :=
  sweepUpto (W.bv x.S x.B x.s x.g) ((W.scr x.S x.B x.s x.g).toNat) i

/-- The work region at a loop head: the table at its stage, the scratch base word, the rest of the view, and the
DECL cells, with the stack area as `partC` has it. -/
def stageMem (F : FlushI I) (W : BvarView I) (x : LArgs I) (i : Nat) (s : MachineData) : SepProp :=
  (⌜F.Tiled x.s x.g⌝ ∗ (DeclCells x.S x.d ∗ BvarCells x.S (stageImg W x i) ∗
      ((x.S + 2048#64) ↦₆₄ W.scr x.S x.B x.s x.g) ∗ W.VR x.S x.B x.s x.g)) ∗
    StackCells x.lo s.noMem

/-- The access facts at a loop head: the part's own (the DECL cells, the view, the stack area, the floor) and
the table's writability, which the sweep's store needs at every iteration. -/
def CutAcc (W : BvarView I) (x : LArgs I) (s : MachineData) : Prop :=
  AccD I x.S x.B x.d ∧ StackArea x.lo s.regs.rsp.toBitVec ∧ I.LoOK x.g x.lo ∧
    x.lo.toNat + (ConLecheX86.Prove.F9.Decl.room + 16) ≤ s.regs.rsp.toBitVec.toNat ∧
    s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
    ConLecheX86.Prove.Store.BvarAcc (W.bv x.S x.B x.s x.g) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
    I.Inv x.s x.g

/-- **The cut table.** The measure counts two steps per entry left to do, so that the loop head, the step head
and the back edge each drop it: `cap_bvar_sweep__loop i` has `2 (N - i) + 1` and `cap_bvar_sweep__next i` has
`2 (N - i)`, with `N = BVAR_LIMIT`. The entry's is the `2 ^ 64` of an unmeasured head, as everywhere else. -/
def cuts (F : FlushI I) (W : BvarView I) (x : LArgs I) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab
    | .entry => "cap_bvar_sweep"
    | .loop _ => "cap_bvar_sweep__loop"
    | .next _ => "cap_bvar_sweep__next"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ (partC I (CellsT I F) (M1 F W) (sweepStep W)).args x s ∧
        (partC I (CellsT I F) (M1 F W) (sweepStep W)).acc x s ∧
        ConLecheX86.Prove.Store.BvarAcc (W.bv x.S x.B x.s x.g) ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop i => fun s => LoopRegs W x t i s ∧ CutAcc W x s
    | .next i => fun s => LoopRegs W x t i s ∧ CutAcc W x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((CellsT I F x.S x.B x.d x.s x.g ∗ StackCells x.lo s.noMem) ∗ R))
    | .loop i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (stageMem F W x i s ∗ R))
    | .next i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (stageMem F W x (i + 1) s ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop i => fun _ => 2 * (65536 - i) + 1
    | .next i => fun _ => 2 * (65536 - i)

/-- **The entry region**: read the table's base and the scratch base out of the state block, clear the counter,
and stand at the loop head with nothing swept (`sweepUpto b scr 0 = b`). -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (F : FlushI I) (W : BvarView I) (x : LArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts F W x R ra t).Region
      ((partC I (CellsT I F) (M1 F W) (sweepStep W)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hwr, hrok⟩ := hpre
  obtain ⟨h14, h15, hlok, hroom⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, harea⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hinv : I.Inv x.s x.g :=
    I.inv_of x.S x.B x.s x.g m _ (SepProp.Satisfies.mono
      (hpick_right (hpick_left (hpick_left (hpick_right hpick_rhere)))) hmem)
  have hr384 : X86WP.RdOK (s.regs.r14.toBitVec + 384#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 384 8 (by omega))
  have hr2048 : X86WP.RdOK (s.regs.r14.toBitVec + 2048#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 2048 8 (by omega))
  simp only [CellsT, Cells, W.v_bvar, BvarCells]
  rw [← h14]
  xrun hk
  xcut (.loop 0)
  · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, by rw [h14], by rw [h14], rfl, by omega⟩,
      ⟨⟨hA, hwS, hwD, hwB⟩, harea, hlok, hroom, h14, h15, hwr, hrok, hinv⟩⟩
  · simp only [stageMem, stageImg, sweepUpto_zero, BvarCells, StackCells]
    rw [← h14]
    simp only [StackCells] at hm
    xnorm_at hm
    xsep hm

set_option maxHeartbeats 2000000 in
/-- **The loop body**: read entry `i`, keep it when its handle is below the scratch base (`jb`), otherwise
zero it; both arms stand at the step head with entry `i` decided, which is the stage image at `i + 1`. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (F : FlushI I) (W : BvarView I) (x : LArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts F W x R ra t).Region
      ((partC I (CellsT I F) (M1 F W) (sweepStep W)).Outcome 0 x R ra t) (.loop i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr8, hr9, hrcx, hi⟩, hacc⟩ := hpre
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, harea, hlok, hroom, h14, h15, hwr, hrok, hinv⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hlen : (W.bv x.S x.B x.s x.g).slots.length = 65536 := (W.ok x.S x.B x.s x.g hinv).len
  have hil : i < (W.bv x.S x.B x.s x.g).slots.length := by omega
  have hrcxn : s.regs.rcx.toBitVec.toNat = i := by rw [hrcx, BitVec.toNat_ofNat]; omega
  have hidx : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = i := by rw [idx4 (by omega), hrcxn]
  have hslen : (stageImg W x i).slots.length = 65536 := by rw [stageImg, sweepUpto_len, hlen]
  have hwr' : X86WP.WrOK s.regs.r8.toBitVec (4 * 65536) := by rw [hr8]; exact hwr
  have hrd : X86WP.RdOK s.regs.r8.toBitVec (4 * 65536) := X86WP.RdOK.of_wr hwr'
  have hslen' : (sweepUpto (W.bv s.regs.r14.toBitVec x.B x.s x.g)
      (W.scr s.regs.r14.toBitVec x.B x.s x.g).toNat i).slots.length = 65536 := by
    rw [h14, sweepUpto_len, hlen]
  simp only [stageMem, stageImg, StackCells, BvarCells, sweepUpto_base]
  rw [← hr8, ← h14]
  xrun hk
  ·
    have hb : (BitVec.setWidth 64 ((sweepUpto (W.bv s.regs.r14.toBitVec x.B x.s x.g)
        (W.scr s.regs.r14.toBitVec x.B x.s x.g).toNat i).slots.getD
          (BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4) 0#32)).ult s.regs.r9.toBitVec = true := by
      assumption
    rw [hidx, h14, stage_getD_self _ _ _ hil, hr9] at hb
    have h32 := ((W.bv x.S x.B x.s x.g).slots.getD i 0#32).isLt
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth] at hb
    have himg : sweepUpto (W.bv x.S x.B x.s x.g) (W.scr x.S x.B x.s x.g).toNat (i + 1)
        = sweepUpto (W.bv x.S x.B x.s x.g) (W.scr x.S x.B x.s x.g).toNat i :=
      sweepUpto_keep _ _ _ hil (by omega)
    xcut (.next i)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hr8, hr9, hrcx, hi⟩,
        ⟨⟨hA, hwS, hwD, hwB⟩, harea, hlok, hroom, h14, h15, hwr, hrok, hinv⟩⟩
    · rw [h14, hr8] at hm
      simp only [stageMem, stageImg, StackCells, BvarCells, sweepUpto_base, himg]
      xnorm_at hm
      xsep hm
    · omega
  ·
    have hb : (BitVec.setWidth 64 ((sweepUpto (W.bv s.regs.r14.toBitVec x.B x.s x.g)
        (W.scr s.regs.r14.toBitVec x.B x.s x.g).toNat i).slots.getD
          (BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4) 0#32)).ult s.regs.r9.toBitVec = false := by
      assumption
    rw [hidx, h14, stage_getD_self _ _ _ hil, hr9] at hb
    have h32 := ((W.bv x.S x.B x.s x.g).slots.getD i 0#32).isLt
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth] at hb
    have himg : sweepUpto (W.bv x.S x.B x.s x.g) (W.scr x.S x.B x.s x.g).toNat (i + 1)
        = BvarImg.put (sweepUpto (W.bv x.S x.B x.s x.g) (W.scr x.S x.B x.s x.g).toNat i) i 0 :=
      sweepUpto_zeroed _ _ _ hil (by omega)
    xcut (.next i)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hr8, hr9, hrcx, hi⟩,
        ⟨⟨hA, hwS, hwD, hwB⟩, harea, hlok, hroom, h14, h15, hwr, hrok, hinv⟩⟩
    · rw [h14, hr8, hidx] at hm
      simp only [stageMem, stageImg, StackCells, BvarCells, sweepUpto_base, himg, BvarImg.put]
      xnorm_at hm
      xsep hm
    · omega

/-- `rcx` after `addq $1, %rcx`. -/
theorem add1_ofNat (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **The step region**: the counter goes up by one and the loop ends after `BVAR_LIMIT` entries. -/
theorem r_next {k : Nat} (hk : XInfixAt code k) (F : FlushI I) (W : BvarView I) (x : LArgs I)
    (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts F W x R ra t).Region
      ((partC I (CellsT I F) (M1 F W) (sweepStep W)).Outcome 0 x R ra t) (.next i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr8, hr9, hrcx, hi⟩, hacc⟩ := hpre
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, harea, hlok, hroom, h14, h15, hwr, hrok, hinv⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hlen : (W.bv x.S x.B x.s x.g).slots.length = 65536 := (W.ok x.S x.B x.s x.g hinv).len
  xrun hk
  ·
    have hne : (s.regs.rcx.toBitVec + 1#64 == 65536#64) = false := by assumption
    rw [hrcx, add1_ofNat] at hne
    have hi1 : i + 1 ≠ 65536 := by intro h; rw [h] at hne; simp at hne
    xcut (.loop (i + 1))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hr8, hr9,
        by rw [hrcx, add1_ofNat], by omega⟩,
        ⟨⟨hA, hwS, hwD, hwB⟩, harea, hlok, hroom, h14, h15, hwr, hrok, hinv⟩⟩
    · simp only [stageMem, StackCells] at hm ⊢
      xnorm_at hm
      xsep hm
    · omega
  ·
    have heq : s.regs.rcx.toBitVec + 1#64 = 65536#64 := by assumption
    rw [hrcx, add1_ofNat] at heq
    have hi1 : i + 1 = 65536 := by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    xend
    have himg : stageImg W x (i + 1)
        = sweepScr (W.bv x.S x.B x.s x.g) (W.scr x.S x.B x.s x.g).toNat := by
      rw [stageImg, hi1]
      exact sweepUpto_all _ _ _ (by omega)
    have hent : stageMem F W x (i + 1) s ⊢
        M1 F W x.S x.B x.d x.s x.g ∗ StackCells x.lo t.noMem := by
      simp only [stageMem, himg, M1, StackCells, hsp]
      exact SepProp.sepConj_mono_left (SepProp.sepConj_mono_right
        (SepProp.entails_trans (SepProp.pure_intro (bvarOKBelow_M1 W x.S x.B x.s x.g hinv))
          (SepProp.pure_intro hinv)))
    refine Or.inl ⟨rfl, ⟨by rw [hsp]; bv_omega, hdf,
      ⟨hbx, hbp, h12, h13, h14', h15'⟩, ?_⟩, hkept, trivial⟩
    apply sysv_ret_mem (by omega)
    rw [hsp] at hm
    simp only [partC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    refine SepProp.Satisfies.mono ?_ hm
    refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine SepProp.sepConj_mono_left ?_
    exact SepProp.entails_trans hent (stage_post ⟨⟨rfl, rfl⟩, hlok⟩)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **`cap_bvar_sweep` meets the contract of part 1**, on every host that holds
its code at any placement `k`, for every view `I`, flush `F` and table split `W`. The three regions above are
its whole proof: the entry, the loop body and the step. -/
theorem capBvarSweep_meets_code {k : Nat} (hk : XInfixAt code k) (F : FlushI I) (W : BvarView I)
    (hwr : ∀ (x : LArgs I) (m : Mem 64) (Fr : SepProp),
      m ⊨ I.V x.S x.B x.s x.g ∗ Fr → I.Acc x.S x.B →
      ConLecheX86.Prove.Store.BvarAcc (W.bv x.S x.B x.s x.g)) :
    CapBvarSweepClaim F W := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  have hV : t.dmem ⊨ I.V x.S x.B x.s x.g ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
        ((⌜F.Tiled x.s x.g⌝ ∗ DeclCells x.S x.d) ∗ StackCells x.lo t.noMem) ∗ R) := by
    have hm := hmem
    simp only [partC, CellsT, Cells] at hm
    exact SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq (by ac_rfl)) hm
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts F W x R ra t).runs_label
    (fun | .entry => r_entry hk F W x R ra t
         | .loop i => r_loop hk F W x R ra t i
         | .next i => r_next hk F W x R ra t i) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hwr x t.dmem _ hV hacc.1.1, hstk.ret (by decide)⟩ hmem

end Cuts

end ConLecheX86.Cap16.BvarSweep
