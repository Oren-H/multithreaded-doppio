import ConLecheX86.F2.Prove.Head.KForm
import ConLecheX86.F2.Prove.Head.Note
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.M3a.Asks
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.Hand.Kept.DoorCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig KnotWords RangeA resH cStackSlack fuelTop)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- The values are closed terms. -/
def ClosedCs (st : Store) (cs : List (BitVec 32)) : Prop := ∀ v ∈ cs, (st.decodeE v.toNat).isSome ∧ st.lbr v.toNat = 0

/-- `n` values are enough for the term: it has no variable from `n` on. -/
def Covers (st : Store) (e n : Nat) : Prop := ∀ E, st.decodeE e = some E → E.looseBVarsBounded n = true

/-- The handles of cells. -/
def hsOf (cs : List (BitVec 32)) : Array Handle := (cs.map BitVec.toNat).toArray

/-- The size mark of a node: the second byte of its first unit. A term whose mark is below 240 is walked without the table. -/
def sizeMark (us : List (BitVec 32)) (h : Nat) : BitVec 8 := (us.getD h 0#32 >>> 8).setWidth 8

/-- What became of the numbered walk's table. -/
def TabAfter {V : KView} (wm : WMem V) (cs : List (BitVec 32)) (k : V.Kept) (st' : Store) (k' : V.Kept) : Prop :=
  (wm.gen k' = wm.gen k ∧ wm.walk k' = wm.walk k) ∨
    (wm.gen k' ≠ wm.gen k ∧ wm.gen k' ≠ 0#32 ∧ TabTrue (hsOf cs) cs.length st' (wm.gen k') (wm.walk k'))

variable (V : KView) [XHost] (wm : WMem V)

/-- **`inst_rev_range_c` on closed values at depth 0**, with what became of the numbered walk's table. -/
def rangeNK (nd : Nat) : Contract (KArgs V RangeA) :=
  rmCQ V { regs := RangeA.regs, res := resH, xcells := RangeA.xcells, xacc := RangeA.xacc, need := nd }
    (fun _ σ _ x => ClosedCs σ.store x.cs ∧ x.cs.length < 2 ^ 16 ∧ x.d = 0 ∧ Covers σ.store x.e x.cs.length) (fun x _ k _ _ σ' k' _ => TabAfter wm x.cs k.kept σ'.store k'.kept ∧
      ((sizeMark k.img.us x.e).toNat < 240 → wm.gen k'.kept = wm.gen k.kept ∧ wm.walk k'.kept = wm.walk k.kept))
    (fun x _ _ => Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d) fuelTop

/-- The arguments of the shared walk: the call's, and the values that the table's slots speak of beside them. -/
structure ShA extends RangeA where
  lows : List (BitVec 32)

/-- All the values: the call's are the end. -/
def ShA.all (x : ShA) : List (BitVec 32) := x.lows ++ x.cs

/-- Their cells, up to the end of the call's. -/
def ShA.xcells (x : ShA) : SepProp := ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.all.length)) x.all

def ShA.xacc (x : ShA) : Prop := RdOK (x.top - BitVec.ofNat 64 (4 * x.all.length)) (4 * x.all.length)

/-- The image's cells without the two words of the numbers. -/
def KNoGen {V : KView} (wm : WMem V) (S B : BitVec 64) (x : KImg V) : SepProp :=
  StoreCells2 B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ wm.rest S B x.kept

/-- The image's cells with `g` and `o` in the two words of the numbers. -/
def KSet {V : KView} (wm : WMem V) (S B : BitVec 64) (x : KImg V) (g o : BitVec 32) : SepProp :=
  KNoGen wm S B x ∗ ((S + 3640#64) ↦₃₂ g) ∗ ((S + 3644#64) ↦₃₂ o)

def KNoGen0 {V : KView} (wm : WMem V) (S B : BitVec 64) (x : KImg V) : SepProp :=
  StoreCells2 B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ wm.rest0 S B x.kept

def KSetE {V : KView} (wm : WMem V) (S B : BitVec 64) (x : KImg V) (g o e : BitVec 32) : SepProp :=
  KNoGen0 wm S B x ∗ ((S + 4020#64) ↦₃₂ e) ∗ ((S + 3640#64) ↦₃₂ g) ∗ ((S + 3644#64) ↦₃₂ o)

def rangeShF (f : RM Handle → RM Handle) (nd : Nat) : Contract (KArgs V ShA) where
  pre a t := KSetE wm a.S a.B a.x (wm.gen a.x.kept - 65536#32) 0#32 2#32 ∗ KnotWords a.S a.lim a.φ a.e ∗ a.a.xcells ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)
  args a t := t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ RangeA.regs a.σ a.a.toRangeA t ∧ KRep V a.fe a.x a.σ ∧ a.φ ≤ fuelTop ∧
    a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧ a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ a.a.d = 0 ∧ wm.gen a.x.kept ≠ 0#32 ∧
    240 ≤ (sizeMark a.x.img.us a.a.e).toNat ∧
    ClosedCs a.σ.store a.a.all ∧ a.a.all.length < 2 ^ 16 ∧ 4 * a.a.all.length ≤ a.a.top.toNat ∧
    TabTrue (hsOf a.a.all) a.a.all.length a.σ.store (wm.gen a.x.kept) (wm.walk a.x.kept) ∧ Covers a.σ.store a.a.e a.a.cs.length
  post a t s := ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ g : BitVec 32, ∃∗ φ' : Nat,
    ⌜f (Red.instRevRangeF2 a.a.e a.a.args 0 a.a.cs.length a.a.d) a.σ = .ok (v, σ') ∧ resH v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ wm.gen x'.kept = wm.gen a.x.kept ∧
      TabTrue (hsOf a.a.all) a.a.all.length σ'.store (wm.gen x'.kept) (wm.walk x'.kept)⌝ ∗
    (KSet wm a.S a.B x' g (wm.old x'.kept) ∗ KnotWords a.S a.lim φ' a.e ∗ a.a.xcells ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := KAcc V a.S a.B a.x ∧ a.a.xacc ∧ StackArea a.lo t.regs.rsp.toBitVec

/-- **`inst_rev_range_c` with the number set back by one.** -/
def rangeShK (nd : Nat) : Contract (KArgs V ShA) := rangeShF V wm (fun m => m) nd

def asksRangeShK (nd : Nat) : Contract (KArgs V ShA) := rangeShF V wm asks nd

def asksRangeNK (nd : Nat) : Contract (KArgs V RangeA) :=
  rmCQ V { regs := RangeA.regs, res := resH, xcells := RangeA.xcells, xacc := RangeA.xacc, need := nd }
    (fun _ σ _ x => ClosedCs σ.store x.cs ∧ x.cs.length < 2 ^ 16 ∧ x.d = 0 ∧ Covers σ.store x.e x.cs.length) (fun x _ k _ _ σ' k' _ => TabAfter wm x.cs k.kept σ'.store k'.kept ∧
      ((sizeMark k.img.us x.e).toNat < 240 → wm.gen k'.kept = wm.gen k.kept ∧ wm.walk k'.kept = wm.walk k.kept))
    (fun x _ _ => asks (Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d)) fuelTop

variable {V} {wm}

omit [XHost] in
theorem kcells_gen (wm : WMem V) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (KNoGen wm S B x ∗ ((S + 3640#64) ↦₃₂ wm.gen x.kept) ∗ ((S + 3644#64) ↦₃₂ wm.old x.kept)) := by
  simp only [KCells, KNoGen, wm.cells, sepConj_assoc]

omit [XHost] in
theorem knogen_opener (wm : WMem V) (S B : BitVec 64) (x : KImg V) : KNoGen wm S B x = (memRegion (S + 4020#64) 4 ∗ KNoGen0 wm S B x) := by
  unfold KNoGen KNoGen0
  rw [wm.opener]; ac_rfl

omit [XHost] in
theorem kset_shut (wm : WMem V) (S B : BitVec 64) (x : KImg V) (g o e : BitVec 32) : KSetE wm S B x g o e ⊢ KSet wm S B x g o := by
  unfold KSetE KSet
  rw [knogen_opener, sepConj_left_comm, sepConj_assoc]
  exact sepConj_mono_left (ConLecheX86.Hand.Kept.WkTab.word_bytes _ _)

omit [XHost] in
theorem kcells_opener (wm : WMem V) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (memRegion (S + 4020#64) 4 ∗ (KNoGen0 wm S B x ∗ ((S + 3640#64) ↦₃₂ wm.gen x.kept) ∗ ((S + 3644#64) ↦₃₂ wm.old x.kept))) := by
  rw [kcells_gen wm, knogen_opener, sepConj_assoc]

theorem wpS_word {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {a : BitVec 64} {F : SepProp}
    (h : ∀ v : BitVec 32, wpS p Q E s (SepProp.Satisfies ((a ↦₃₂ v) ∗ F))) : wpS p Q E s (SepProp.Satisfies (memRegion a 4 ∗ F)) := fun m hm k hk => by
  have h5 := SepProp.Satisfies.mono (sepConj_mono_left (ConLecheX86.Hand.Kept.WkTab.bytes_word a)) hm
  rw [sepExists_sepConj] at h5
  obtain ⟨hh, ⟨v, hv⟩, h2⟩ := h5
  exact h v m ⟨hh, hv, h2⟩ k hk

def KAtE (wm : WMem V) {β : Type} (y : KArgs V β) (x : KImg V) (g o e : BitVec 32) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) : SepProp :=
  KSetE wm y.S y.B x g o e ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

/-- The memory of a call with `g` and `o` in the two words of the numbers. -/
def KAtS (wm : WMem V) {β : Type} (y : KArgs V β) (x : KImg V) (g o : BitVec 32) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) : SepProp :=
  KSet wm y.S y.B x g o ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

def KAtG (wm : WMem V) {β : Type} (y : KArgs V β) (x : KImg V) (g o : BitVec 32) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) : SepProp :=
  (KNoGen0 wm y.S y.B x ∗ ((y.S + 3640#64) ↦₃₂ g) ∗ ((y.S + 3644#64) ↦₃₂ o)) ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

omit [XHost] in
theorem kAtS_opener (wm : WMem V) {β : Type} (y : KArgs V β) (x : KImg V) (g o : BitVec 32) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    KAtS wm y x g o φ xc r F = (memRegion (y.S + 4020#64) 4 ∗ KAtG wm y x g o φ xc r F) := by
  unfold KAtS KAtG KSet
  rw [knogen_opener]
  generalize KNoGen0 wm y.S y.B x = K
  ac_rfl

/-- **The call rule of the shared walk.** -/
theorem wpS_callSh {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {nd : Nat} {fm : RM Handle → RM Handle}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rangeShF V wm fm nd).Meets 0 f) (y : KArgs V ShA)
    (hmem : P ⊢ KAtE wm y y.x (wm.gen y.x.kept - 65536#32) 0#32 2#32 y.φ (y.a.xcells) s.regs.rsp.toBitVec F)
    (hargs : (rangeShF V wm fm nd).args y (callEntry s 0).noMem) (hacc : (rangeShF V wm fm nd).acc y (callEntry s 0).noMem)
    (hroom : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg V) (g : BitVec 32) (φ' : Nat),
      fm (Red.instRevRangeF2 y.a.e y.a.args 0 y.a.cs.length y.a.d) y.σ = .ok (v, σ') → resH v σ' (afterCall s s').noMem → KRep V y.fe x' σ' → KGeom V y.x x' →
      y.σ.store.Ext σ'.store → φ' ≤ y.φ → KPadsKept y.σ.store σ'.store y.x.img x'.img → wm.gen x'.kept = wm.gen y.x.kept →
      TabTrue (hsOf y.a.all) y.a.all.length σ'.store (wm.gen x'.kept) (wm.walk x'.kept) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAtS wm y x' g (wm.old x'.kept) φ' (y.a.xcells) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf hargs ?_ ?_ hacc ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KSetE wm y.S y.B y.x (wm.gen y.x.kept - 65536#32) 0#32 2#32 ∗ KnotWords y.S y.lim y.φ y.e ∗
        y.a.xcells ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAtE]
    rw [hsplit]
    xent
  · intro s' _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rangeShF, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', g, φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hpads, hg, ht⟩, hh1⟩ := hh1
    refine hret s' v σ' x' g φ' hm hres hrep' hgeom hext hφ hpads hg ht mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAtS, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have harea : StackArea y.lo (callEntry s 0).noMem.regs.rsp.toBitVec := hacc.2.2
    have e : (callEntry s 0).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at harea
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end ConLecheX86.F2.Prove.Head
