import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

/-- **`inOut` at fires that are live in `σ`**: the out cell the caller of `ib_install` carries (form (A)). -/
def inOutL (σ : RState) (x : InA) (cs : List CInfoH) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ fvs : List RecRuleFireH, ⌜∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ.store fv⌝ ∗ inOutF x cs fvs s rt rt'

/-- **`inOutF` owns no read-only chunk** (as `IndDeclSmall.inOut_noRO`). -/
theorem inOutF_noRO (x : InA) (cs : List CInfoH) (fvs : List RecRuleFireH) (s : MachineData)
    (rt rt' : BitVec 64) : SepProp.NoRO (inOutF x cs fvs s rt rt') := by
  refine SepProp.NoRO.sepExists fun dws => SepProp.NoRO.sepExists fun rws =>
    SepProp.NoRO.sepExists fun W => ?_
  repeat (first
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact SepProp.NoRO.memRegion _ _
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.pure _) ?_
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) ?_
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) ?_)

/-- **`inOutL` owns no read-only chunk.** -/
theorem inOutL_noRO (σ : RState) (x : InA) (cs : List CInfoH) (s : MachineData) (rt rt' : BitVec 64) :
    SepProp.NoRO (inOutL σ x cs s rt rt') :=
  SepProp.NoRO.sepExists fun fvs => (SepProp.NoRO.pure _).sepConj (inOutF_noRO x cs fvs s rt rt')

/-- Named fires that are live give `inOutL`. -/
theorem inOutF_inOutL {σ : RState} {x : InA} {cs : List CInfoH} {fvs : List RecRuleFireH} {s : MachineData}
    {rt rt' : BitVec 64} (hfl : ∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ.store fv) :
    inOutF x cs fvs s rt rt' ⊢ inOutL σ x cs s rt rt' :=
  entails_trans (pure_intro hfl) (sepExists_intro (P := fun fvs =>
    ⌜∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ.store fv⌝ ∗ inOutF x cs fvs s rt rt') fvs)

variable (T : TierI) [XHost]

def lendKeepF (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (wr : IArgs T InA → SepProp) (a : IArgs T InA) (t s : MachineData) : SepProp :=
  ∃∗ v : List CInfoH, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
    ⌜(((do
          let cs ← @blockConstantsF2 RState T.I a.a.p
          @bumpLGenN RState T.I cs.length
          pure cs) : AM RState (List CInfoH)) a.σ = .ok (v, σ') ∧ (inSig FA nd).res v σ' s ∧
        KRep T.V ((inSig FA nd).view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
        KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl) ∧
      (∃ recs : List (BitVec 64), recs.length = v.length ∧
        ∀ j (h1 : j < recs.length) (h2 : j < v.length), CR x'.env recs[j] v[j])⌝ ∗
    (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
      (wr a ∗ inOutL σ' a.a v s a.rt rt') ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

theorem lendKeepF_noRO {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {FA : RO → BitVec 64 → BlockShape → Prop}
    {nd : Nat} {wr : IArgs T InA → SepProp} (hwr : ∀ a, SepProp.NoRO (wr a)) (a : IArgs T InA)
    (t s : MachineData) : SepProp.NoRO (lendKeepF T CR FA nd wr a t s) := by
  unfold lendKeepF
  refine SepProp.NoRO.sepExists fun v => SepProp.NoRO.sepExists fun σ' => SepProp.NoRO.sepExists fun x' =>
    SepProp.NoRO.sepExists fun φ' => SepProp.NoRO.sepExists fun rt' => ?_
  exact (SepProp.NoRO.pure _).sepConj ((T.cells_noRO _ _ _).sepConj ((KnotWords_noRO _ _ _ _).sepConj
    ((IbRoom_noRO _ _ _ _).sepConj (((hwr a).sepConj (inOutL_noRO _ _ _ _ _ _)).sepConj
      (SepProp.NoRO.memRegion _ _)))))

theorem post_lendKeepF (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop)
    (nd : Nat) (wr : IArgs T InA → SepProp) (hxw : ∀ a : IArgs T InA, (inSig FA nd).xcells a.a ⊢ wr a ∗ anyHeap)
    (a : IArgs T InA) (t s : MachineData) :
    (installIC T CR FA nd).post a t s ⊢ lendKeepF T CR FA nd wr a t s ∗ anyHeap := by
  simp only [installIC, lendKeepF]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
    sepExists_elim fun rt' => sepExists_elim fun fvs => pure_elim fun hφ => ?_
  obtain ⟨hA, hX, hfl⟩ := hφ
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (hxw a))))) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (inOutF_inOutL (σ := σ') hfl)))))) ?_
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro v))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro σ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro x'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro φ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro rt'))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro ⟨hA, hX⟩))
  xent

theorem installIC_lend {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {FA : RO → BitVec 64 → BlockShape → Prop}
    {nd : Nat} {wr : IArgs T InA → SepProp} {f : Int64} (hwr : ∀ a, SepProp.NoRO (wr a))
    (hxw : ∀ a : IArgs T InA, (inSig FA nd).xcells a.a ⊢ wr a ∗ anyHeap)
    (hc : (installIC T CR FA nd).Meets 0 f) (y : IArgs T InA) (Own Lent X : SepProp) (hl : Lends Own Lent)
    (hx : Lent ∗ (X ∗ wr y) ⊢ (inSig FA nd).xcells y.a) :
    (lendC (installIC T CR FA nd) (fun _ _ => Own) (lendPassX T wr y X)
      (lendKeepF T CR FA nd wr)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (lendPassX T wr y X) (lendKeepF T CR FA nd wr)
    (fun _ _ => hl) ?_ (post_lendKeepF T CR FA nd wr hxw) (lendKeepF_noRO T hwr)
  intro a t
  simp only [lendPassX, installIC, ibC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hx))))
  xent

theorem wpS_callIX_lendF {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {FA : RO → BitVec 64 → BlockShape → Prop} {nd : Nat}
    {wr : IArgs T InA → SepProp} (hwr : ∀ a, SepProp.NoRO (wr a))
    (hxw : ∀ a : IArgs T InA, (inSig FA nd).xcells a.a ⊢ wr a ∗ anyHeap)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (installIC T CR FA nd).Meets 0 f) (y : IArgs T InA) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ (X ∗ wr y) ⊢ (inSig FA nd).xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (Own ∗ (X ∗ wr y)) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : (inSig FA nd).regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + (inSig FA nd).need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : (inSig FA nd).xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : List CInfoH) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      ((do
          let cs ← @blockConstantsF2 RState T.I y.a.p
          @bumpLGenN RState T.I cs.length
          pure cs) : AM RState (List CInfoH)) y.σ = .ok (v, σ') →
      (inSig FA nd).res v σ' (afterCall s s').noMem →
      KRep T.V ((inSig FA nd).view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' →
      y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      (∃ recs : List (BitVec 64), recs.length = v.length ∧
        ∀ j (h1 : j < recs.length) (h2 : j < v.length), CR x'.env recs[j] v[j]) →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt'
          ((Own ∗ X) ∗ (wr y ∗ inOutL σ' y.a v (afterCall s s').noMem y.rt rt'))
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
  refine wpS_callR' htgt (installIC_lend T hwr hxw hc y Own Lent X hl hx) (x := y) (F := X ∗ F) (D := 8)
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
    simp only [lendC, lendKeepF] at hh1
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

end ConLecheX86.F2.Prove.F11.Blk
