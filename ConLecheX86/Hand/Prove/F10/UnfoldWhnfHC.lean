import ConLecheX86.F2.Prove.F10.UnfoldWhnfC2
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M3b.Runs
import ConLecheX86.M3a.RedLink
import ConLecheX86.M3c.DefeqRead
import ConLecheX86.Prove.F7.WcR5Aux

open ConLeche
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KAt KAcc KRep KGeom rmC)
open ConLecheX86.Prove.F7 (HD LiveE)

namespace ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC

section Form

variable (V : KView) [XHost]

/-- **The knot form with a fact over the model's arguments** (see the module doc). -/
def rmCF {α β : Type} (sig : ConLecheX86.Prove.F7.KSig α β) (xf : EnvV → RState → α → Prop)
    (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) :=
  { rmC V sig m n with args := fun a t => (rmC V sig m n).args a t ∧ xf a.fe a.σ a.a }

/-- **THE CALL RULE OF `rmCF`**: `wpS_callK` with the caller's fact `xf y.fe y.σ y.a`. -/
theorem wpS_callKF {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ConLecheX86.Prove.F7.KSig β γ} {xf : EnvV → RState → β → Prop}
    {m : β → EnvV → Bool → RM γ} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmCF V sig xf m n).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem) (hxf : xf y.fe y.σ y.a)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ →
      ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (sig.xcells y.a) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
        sig.xcells y.a ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hxf⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rmCF, rmC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end Form

section Contract

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

def UnfoldableAt (fe : EnvV) (σ : RState) (x : HD) : Prop :=
  M3c.unfoldableHeadH fe x.i σ = .ok (true, σ)

def uwhC (n nu : Nat) : Contract (KArgs V HD) :=
  rmCF V { regs := ConLecheX86.F2.Prove.F7.UnfoldWhnf.uwcRegs, res := ConLecheX86.Prove.F7.resOH, need := nu }
    UnfoldableAt (fun x fe e => M3c.unfoldWhnfCHF2 (K fe n e) fe x.d x.i) n

end Contract

/-! ## What the head test says of the head -/

section Model

open ConLecheX86.Model.M3c

theorem headView_run {σ : RState} {a hd : Handle} {v : NodeE} (hh : Red.appFnS σ.store a = some hd)
    (hv : σ.store.viewE? hd = some v) : headViewH a σ = .ok (v, σ) :=
  (ConLecheX86.Prove.F7.RM.bind_ok (m := Red.appFn a) (ConLecheX86.Link.Red.appFn_ok.mpr ⟨hh, rfl⟩)).trans
    (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)

/-- **What `unfoldableHeadH … = true` reads**: the head `hd` of the spine, a constant `nm us` naming the definition
`cv` (in the view), the level list `us` as long as `cv`'s level parameters. -/
theorem unfoldable_facts {fe : EnvV} {σ : RState} {a : Handle}
    (hu : unfoldableHeadH fe a σ = .ok (true, σ)) :
    ∃ hd nm us cv val hint, Red.appFnS σ.store a = some hd ∧ σ.store.viewE? hd = some (.const nm us) ∧
      fe.findV σ.store nm = some (.defnInfo cv val hint) ∧ σ.store.lsLen? us = some cv.lps.length := by
  unfold unfoldableHeadH at hu
  obtain ⟨v, s1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp hu
  unfold headViewH at h1
  obtain ⟨hd, s0, ha, hv⟩ := ConLecheX86.Link.RM.bind_ok.mp h1
  obtain ⟨ha, e0⟩ := ConLecheX86.Link.Red.appFn_ok.mp ha
  rw [e0] at hv
  obtain ⟨hv, e1⟩ := ConLecheX86.Link.viewE_ok.mp hv
  rw [e1] at h2
  rcases v with ⟨i⟩ | ⟨idx, ty⟩ | ⟨u⟩ | ⟨nm, us⟩ | ⟨f, x⟩ | ⟨ty, b⟩ | ⟨ty, b⟩ | ⟨ty, val, b⟩ | ⟨k⟩ | ⟨str⟩ |
    ⟨sn, idx, e⟩
  · exact absurd h2 (by intro h; cases h)
  · exact absurd h2 (by intro h; cases h)
  · exact absurd h2 (by intro h; cases h)
  · obtain ⟨o, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨e2, e3⟩ := ConLecheX86.Link.findC_ok.mp h3
    rw [e2, e3] at h4
    generalize hfo : fe.findV σ.store nm = o' at h4
    rcases o' with _ | ⟨c⟩
    · exact absurd h4 (by intro h; cases h)
    · rcases c with ⟨cv0⟩ | ⟨cv, val, hint⟩ | ⟨cv0⟩ | ⟨cv0, caps⟩ | ⟨cv0, np, nf, ind⟩ | ⟨cv0, mi, rp, isK, rules⟩
      · exact absurd h4 (by intro h; cases h)
      · obtain ⟨L, s3, h5, h6⟩ := ConLecheX86.Link.RM.bind_ok.mp h4
        obtain ⟨h5, -⟩ := ConLecheX86.Link.lsLen_ok.mp h5
        have h7 : (L == cv.lps.length) = true := by injection h6 with h; injection h
        rw [beq_iff_eq.mp h7] at h5
        exact ⟨hd, nm, us, cv, val, hint, ha, hv, hfo, h5⟩
      all_goals exact absurd h4 (by intro h; cases h)
  all_goals exact absurd h2 (by intro h; cases h)

/-- `unfoldableHeadH … = true` from the facts it reads. -/
theorem unfoldable_of_facts {fe : EnvV} {σ : RState} {a hd nm us : Handle} {cv : CValH} {val : Handle}
    {hint : ReducibilityHint}
    (hh : Red.appFnS σ.store a = some hd) (hv : σ.store.viewE? hd = some (.const nm us))
    (hd' : fe.findV σ.store nm = some (.defnInfo cv val hint)) (hL : σ.store.lsLen? us = some cv.lps.length) :
    unfoldableHeadH fe a σ = .ok (true, σ) := by
  have hr := headView_run hh hv
  have hf : findC fe nm σ = .ok (some (.defnInfo cv val hint), σ) :=
    ConLecheX86.Link.findC_ok.mpr ⟨hd'.symm, rfl⟩
  have hl : lsLen us σ = .ok (cv.lps.length, σ) := ConLecheX86.Link.lsLen_ok.mpr ⟨hL, rfl⟩
  have h2 : unfoldableHeadH fe a σ = .ok (cv.lps.length == cv.lps.length, σ) :=
    (ConLecheX86.Prove.F7.RM.bind_ok hr).trans ((ConLecheX86.Prove.F7.RM.bind_ok hf).trans
      ((ConLecheX86.Prove.F7.RM.bind_ok hl).trans rfl))
  rw [h2, beq_self_eq_true]

/-- **The head stays unfoldable when the store only grows** and the view's lookup is the same (the store's
declaration words, `findV_stable` at two states that stand for the same view). -/
theorem unfoldable_ext {fe : EnvV} {σ σ' : RState} {a : Handle} (hx : σ.store.Ext σ'.store)
    (hfind : ∀ n, fe.findV σ'.store n = fe.findV σ.store n)
    (hu : unfoldableHeadH fe a σ = .ok (true, σ)) : unfoldableHeadH fe a σ' = .ok (true, σ') := by
  obtain ⟨hd, nm, us, cv, val, hint, hh, hv, hf, hl⟩ := unfoldable_facts hu
  exact unfoldable_of_facts (ConLecheX86.Prove.F7.WhnfCore.R5Aux.appFnS_ext hx _ _ hh)
    (ConLecheX86.Prove.F7.WhnfCore.R5Aux.viewE_ext hx hv) ((hfind nm).trans hf)
    (ConLecheX86.Prove.F7.WhnfCore.R5Aux.lsLen_ext hx hl)

end Model

end ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC
