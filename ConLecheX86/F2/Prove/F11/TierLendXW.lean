import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TierLendXW

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable (T : TierI) [XHost]

/-- What the caller keeps of an `ibXC` post: `lendKeep` with the image's fact `xpost` and the writable records
`wr a` taken back. -/
def lendKeepX {β γ : Type} (sig : ISig β γ) (m : β → EnvV → RM γ)
    (xpost : IArgs T β → γ → MachineData → KImg T.V → Prop) (wr : IArgs T β → SepProp)
    (a : IArgs T β) (t s : MachineData) : SepProp :=
  ∃∗ v : γ, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
    ⌜(m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
      KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl) ∧ xpost a v s x'⌝ ∗
    (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
      (wr a ∗ sig.out a.a v s a.rt rt') ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

theorem lendKeepX_noRO {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    {xpost : IArgs T β → γ → MachineData → KImg T.V → Prop} {wr : IArgs T β → SepProp}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt')) (hwr : ∀ a, SepProp.NoRO (wr a))
    (a : IArgs T β) (t s : MachineData) :
    SepProp.NoRO (lendKeepX T sig m xpost wr a t s) := by
  unfold lendKeepX
  refine SepProp.NoRO.sepExists fun v => SepProp.NoRO.sepExists fun σ' => SepProp.NoRO.sepExists fun x' =>
    SepProp.NoRO.sepExists fun φ' => SepProp.NoRO.sepExists fun rt' => ?_
  exact (SepProp.NoRO.pure _).sepConj ((T.cells_noRO _ _ _).sepConj ((KnotWords_noRO _ _ _ _).sepConj
    ((IbRoom_noRO _ _ _ _).sepConj (((hwr a).sepConj (hout _ _ _ _ _)).sepConj
      (SepProp.NoRO.memRegion _ _)))))

theorem post_lendKeepX {β γ : Type} (sig : ISig β γ) (m : β → EnvV → RM γ)
    (xpost : IArgs T β → γ → MachineData → KImg T.V → Prop) (wr : IArgs T β → SepProp)
    (hxw : ∀ a : IArgs T β, sig.xcells a.a ⊢ wr a ∗ anyHeap) (a : IArgs T β) (t s : MachineData) :
    (ConLecheX86.F2.Prove.F11.G2.ibXC T sig m xpost).post a t s ⊢ lendKeepX T sig m xpost wr a t s ∗ anyHeap := by
  simp only [ConLecheX86.F2.Prove.F11.G2.ibXC, lendKeepX]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
    sepExists_elim fun rt' => pure_elim fun hφ => ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (hxw a))))) ?_
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro v))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro σ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro x'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro φ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro rt'))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
  xent

/-- What the caller passes beside the lent cells: `lendPass` with the writable records `wr a`. -/
def lendPassX {β : Type} (wr : IArgs T β → SepProp) (y : IArgs T β) (X : SepProp) (a : IArgs T β)
    (t : MachineData) : SepProp :=
  ⌜a = y⌝ ∗ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    (X ∗ wr a) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **An `ibXC` callee met with lending** (`ibC_lend` with the image's fact and the writable records). -/
theorem ibXC_lend {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    {xpost : IArgs T β → γ → MachineData → KImg T.V → Prop} {wr : IArgs T β → SepProp} {f : Int64}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt')) (hwr : ∀ a, SepProp.NoRO (wr a))
    (hxw : ∀ a : IArgs T β, sig.xcells a.a ⊢ wr a ∗ anyHeap)
    (hc : (ConLecheX86.F2.Prove.F11.G2.ibXC T sig m xpost).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp) (hl : Lends Own Lent)
    (hx : Lent ∗ (X ∗ wr y) ⊢ sig.xcells y.a) :
    (lendC (ConLecheX86.F2.Prove.F11.G2.ibXC T sig m xpost) (fun _ _ => Own) (lendPassX T wr y X)
      (lendKeepX T sig m xpost wr)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (lendPassX T wr y X) (lendKeepX T sig m xpost wr)
    (fun _ _ => hl) ?_ (post_lendKeepX T sig m xpost wr hxw) (lendKeepX_noRO T hout hwr)
  intro a t
  simp only [lendPassX, ConLecheX86.F2.Prove.F11.G2.ibXC, ibC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hx))))
  xent

/-! ## `ibXC`: the call rule -/

/-- **THE CALL RULE OF `ibXC` WITH LENDING**: `wpS_callI_lend` with the image's fact `xpost` handed to the
continuation and the writable records `wr y` handed in and taken back. -/
theorem wpS_callIX_lend {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    {xpost : IArgs T β → γ → MachineData → KImg T.V → Prop} {wr : IArgs T β → SepProp}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt')) (hwr : ∀ a, SepProp.NoRO (wr a))
    (hxw : ∀ a : IArgs T β, sig.xcells a.a ⊢ wr a ∗ anyHeap)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ConLecheX86.F2.Prove.F11.G2.ibXC T sig m xpost).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ (X ∗ wr y) ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (Own ∗ (X ∗ wr y)) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl → xpost y v (afterCall s s').noMem x' →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt'
          ((Own ∗ X) ∗ (wr y ∗ sig.out y.a v (afterCall s s').noMem y.rt rt'))
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt (ibXC_lend T hout hwr hxw hc y Own Lent X hl hx) (x := y) (F := X ∗ F) (D := 8)
    (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((Own ∗ (⌜y = y⌝ ∗ (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (X ∗ wr y) ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)))) ∗ (X ∗ F))
    rw [pure_sepConj_of_true rfl]
    simp only [IAt]
    rw [hsplit]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_right (sepConj_mono_left hdup)))))) ?_
    xent
  ·
    refine ⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lendC, lendKeepX] at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [show ∀ (A B C D : SepProp), (A ∗ ((B ∗ (C ∗ D)) ∗ (X ∗ F))) = (C ∗ (A ∗ ((B ∗ D) ∗ (X ∗ F)))) from
      fun A B C D => by ac_rfl, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, hxp⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' hxp mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (ConLecheX86.Prove.F7.any_absorb hm')
  ·
    refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- `xcallIXL hout hwr hxw hc with y Own Lent X (frame := f)`: a call to an `ibXC` function with lending. -/
macro_rules
  | `(tactic| xcallIXL $hout $hwr $hxw $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callIX_lend _ (F := ?$f:ident) $hout $hwr $hxw (by xtgt) $h $y
      $o $l $x ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea
      ?hal ?hdf ?hret ?hend)

/-! ## `ibWC`: the lending contract (its post is `ibC`'s, with the writable records taken back) -/

/-- What the caller keeps of an `ibWC` (or `ibC`) post with the writable records `wr a` taken back. -/
def lendKeepR {β γ : Type} (sig : ISig β γ) (m : β → EnvV → RM γ) (wr : IArgs T β → SepProp)
    (a : IArgs T β) (t s : MachineData) : SepProp :=
  ∃∗ v : γ, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
    ⌜m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
      KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl⌝ ∗
    (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
      (wr a ∗ sig.out a.a v s a.rt rt') ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

theorem lendKeepR_noRO {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ} {wr : IArgs T β → SepProp}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt')) (hwr : ∀ a, SepProp.NoRO (wr a))
    (a : IArgs T β) (t s : MachineData) : SepProp.NoRO (lendKeepR T sig m wr a t s) := by
  unfold lendKeepR
  refine SepProp.NoRO.sepExists fun v => SepProp.NoRO.sepExists fun σ' => SepProp.NoRO.sepExists fun x' =>
    SepProp.NoRO.sepExists fun φ' => SepProp.NoRO.sepExists fun rt' => ?_
  exact (SepProp.NoRO.pure _).sepConj ((T.cells_noRO _ _ _).sepConj ((KnotWords_noRO _ _ _ _).sepConj
    ((IbRoom_noRO _ _ _ _).sepConj (((hwr a).sepConj (hout _ _ _ _ _)).sepConj
      (SepProp.NoRO.memRegion _ _)))))

theorem post_lendKeepR {β γ : Type} (sig : ISig β γ) (wpre : β → SepProp) (m : β → EnvV → RM γ)
    (wargs : IArgs T β → Prop) (wr : IArgs T β → SepProp)
    (hxw : ∀ a : IArgs T β, sig.xcells a.a ⊢ wr a ∗ anyHeap) (a : IArgs T β) (t s : MachineData) :
    (ibWC T sig wpre m wargs).post a t s ⊢ lendKeepR T sig m wr a t s ∗ anyHeap := by
  simp only [ibWC, ibC, lendKeepR]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
    sepExists_elim fun rt' => pure_elim fun hφ => ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (hxw a))))) ?_
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro v))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro σ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro x'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro φ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro rt'))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
  xent

/-- What the caller passes to an `ibWC` callee: the read-only part `X`, the writable records `wr a` and the
written cells `wpre a.a`, beside the lent records. -/
def lendPassXW {β : Type} (wpre : β → SepProp) (wr : IArgs T β → SepProp) (y : IArgs T β) (X : SepProp)
    (a : IArgs T β) (t : MachineData) : SepProp :=
  ⌜a = y⌝ ∗ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    ((X ∗ wr a) ∗ wpre a.a) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **An `ibWC` callee met with lending**: the caller lends `Own` as `Lent`, passes `X`, the writable records
`wr y` and the written cells `wpre y.a` beside it. -/
theorem ibWC_lendXW {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ}
    {wargs : IArgs T β → Prop} {wr : IArgs T β → SepProp} {f : Int64}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt')) (hwr : ∀ a, SepProp.NoRO (wr a))
    (hxw : ∀ a : IArgs T β, sig.xcells a.a ⊢ wr a ∗ anyHeap)
    (hc : (ibWC T sig wpre m wargs).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp) (hl : Lends Own Lent)
    (hx : Lent ∗ (X ∗ wr y) ⊢ sig.xcells y.a) :
    (lendC (ibWC T sig wpre m wargs) (fun _ _ => Own) (lendPassXW T wpre wr y X)
      (lendKeepR T sig m wr)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (lendPassXW T wpre wr y X) (lendKeepR T sig m wr)
    (fun _ _ => hl) ?_ (post_lendKeepR T sig wpre m wargs wr hxw) (lendKeepR_noRO T hout hwr)
  intro a t
  simp only [lendPassXW, ibWC, ibC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (sepConj_mono_left hx)))))
  xent

/-! ## `ibWC`: the call rule -/

/-- **THE CALL RULE OF `ibWC` WITH LENDING**: `wpS_callI_lend` with the written cells `wpre y.a` and the writable
records `wr y` handed in beside the lent records, and the ghost facts `wargs y` discharged at the call. -/
theorem wpS_callIW_lendXW {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ} {wargs : IArgs T β → Prop}
    {wr : IArgs T β → SepProp}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt')) (hwr : ∀ a, SepProp.NoRO (wr a))
    (hxw : ∀ a : IArgs T β, sig.xcells a.a ⊢ wr a ∗ anyHeap)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibWC T sig wpre m wargs).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ (X ∗ wr y) ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt ((Own ∗ (X ∗ wr y)) ∗ wpre y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl) (hw : wargs y)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt'
          ((Own ∗ X) ∗ (wr y ∗ sig.out y.a v (afterCall s s').noMem y.rt rt'))
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt (ibWC_lendXW T hout hwr hxw hc y Own Lent X hl hx) (x := y) (F := X ∗ F) (D := 8)
    (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((Own ∗ (⌜y = y⌝ ∗ (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        ((X ∗ wr y) ∗ wpre y.a) ∗
          memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)))) ∗ (X ∗ F))
    rw [pure_sepConj_of_true rfl]
    simp only [IAt]
    rw [hsplit]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left hdup))))))) ?_
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, hw⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lendC, lendKeepR] at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [show ∀ (A B C D : SepProp), (A ∗ ((B ∗ (C ∗ D)) ∗ (X ∗ F))) = (C ∗ (A ∗ ((B ∗ D) ∗ (X ∗ F)))) from
      fun A B C D => by ac_rfl, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (ConLecheX86.Prove.F7.any_absorb hm')
  ·
    refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- `xcallIWL hout hwr hxw hc with y Own Lent X (frame := f)`: a call to an `ibWC` function with lending. -/
macro_rules
  | `(tactic| xcallIWL $hout $hwr $hxw $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callIW_lendXW _ (F := ?$f:ident) $hout $hwr $hxw (by xtgt) $h $y
      $o $l $x ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc
      ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.F2.Prove.F11
