import ConLecheX86.Prove.F9.ClCheckCapTiers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.Prove.Cap (Args reads inWords outWords capTiersC outWords_full)

namespace ConLecheX86.Prove.F9.ClCheckCap

structure TierLaw (I : Iface) (TI : TierI I) (tier : I.P.St → I.P.St) (Ok : I.P.St → Prop)
    (Lv : I.P.St → I.G → I.P.Rec → Prop) (Xt : BitVec 64 → BitVec 64 → SepProp) where
  GtR : BitVec 64 → BitVec 64 → I.P.St → I.G → I.G → Prop
  v_out : ∀ S B σ g, (∃ b pb rs, I.P.front b pb = .ok (σ, rs)) →
    ((TI.tw S B σ g).small = 0 ∨ ConLecheX86.Prove.Cap.scrBase (TI.tw S B σ g).P ≤ (TI.tw S B σ g).A) →
    ((reads S (TI.tw S B σ g) ∗ cellsAt S (outWords (TI.tw S B σ g))) ∗ TI.VT S B σ g) ∗ Xt S B ⊢
      ∃∗ g', ⌜GtR S B σ g g'⌝ ∗ I.V S B (tier σ) g'
  ok : ∀ S B σ g g', GtR S B σ g g' → Ok σ
  live : ∀ S B σ g g' rs r, GtR S B σ g g' → (∃ b pb, I.P.front b pb = .ok (σ, rs)) →
    ((TI.tw S B σ g).small = 0 ∨ ConLecheX86.Prove.Cap.scrBase (TI.tw S B σ g).P ≤ (TI.tw S B σ g).A) →
    r ∈ rs → I.Live σ r → Lv (tier σ) g' r
  lo : ∀ S B σ g g' lo, GtR S B σ g g' → I.LoOK g lo → I.LoOK g' lo

/-- **The full map's tier law**: `cap_tiers` writes nothing (`outWords_full`), the state and its layout stay. -/
def tierLaw_full (I : Iface) (TI : TierI I) (hfull : ∀ S B σ g, (TI.tw S B σ g).small = 0)
    (Lv : I.P.St → I.G → I.P.Rec → Prop)
    (hlv : ∀ σ g rs r, (∃ b pb, I.P.front b pb = .ok (σ, rs)) → r ∈ rs → I.Live σ r → Lv σ g r) :
    TierLaw I TI (fun σ => σ) (fun _ => True) Lv (fun _ _ => emp) where
  GtR _ _ _ g g' := g' = g
  v_out S B σ g _ _ := by
    refine entails_trans ?_ (sepExists_intro g)
    refine Entails.pure_right rfl ?_
    exact Entails.of_eq (by simp only [sepConj_emp]; rw [outWords_full _ (hfull S B σ g), TI.v_tier])
  ok _ _ _ _ _ _ := trivial
  live _ _ σ g g' rs r hg hf _ hr h := by
    obtain rfl : g' = g := hg
    exact hlv σ _ rs r hf hr h
  lo _ _ _ _ _ _ hg h := by
    obtain rfl : _ = _ := hg
    exact h

variable [XHost] (I : Iface) (TI : TierI I) (Bf lof : CallArgs → BitVec 64)

theorem tiers_post {tier : I.P.St → I.P.St} {Ok : I.P.St → Prop} {Lv : I.P.St → I.G → I.P.Rec → Prop}
    {Xt : BitVec 64 → BitVec 64 → SepProp} (TL : TierLaw I TI tier Ok Lv Xt)
    (Tl : I.P.St → I.G → Prop)
    (a : CallArgs)
    (hT : ∀ (q : FrontGhost I), frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q →
      ∀ g', TL.GtR (Wof a) (Bf a) q.σ0 q.g0 g' →
      I.V (Wof a) (Bf a) (tier q.σ0) g' ⊢ ⌜Tl (tier q.σ0) g'⌝ ∗ I.V (Wof a) (Bf a) (tier q.σ0) g')
    (e e' : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    (tiersC I TI Bf lof).post a e e' ∗ Xt (Wof a) (Bf a) ⊢
      FrontOutT I tier Ok Lv Tl a.b a.pb (Wof a) (Bf a) (lof a) e ∗ anyHeap := by
  simp only [tiersC, exG]
  rw [sepExists_sepConj]
  refine sepExists_elim (fun q => entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_elim (fun hqr => ?_)))
  obtain ⟨hq, hres⟩ := hqr
  have hq' := hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq'
  have hfr : ∃ b pb rs, I.P.front b pb = .ok (q.σ0, rs) := ⟨_, _, _, h1⟩
  have hout := TL.v_out (Wof a) (Bf a) q.σ0 q.g0 hfr hres
  simp only [capTiersC, hS]
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap emp))
  rw [sepConj_emp]
  refine entails_trans (Entails.of_eq (Q := ((DeclCells (Wof a) q.d ∗
    (((reads (Wof a) (TI.tw (Wof a) (Bf a) q.σ0 q.g0) ∗ cellsAt (Wof a) (outWords (TI.tw (Wof a) (Bf a) q.σ0 q.g0))) ∗
      TI.VT (Wof a) (Bf a) q.σ0 q.g0) ∗ Xt (Wof a) (Bf a))) ∗ OrderCells (Wof a) q.ob q.os) ∗ StackCells (lof a) e)
    (by unfold frontRest; ac_rfl)) ?_
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hout))) ?_
  rw [sepConj_sepExists, sepExists_sepConj, sepExists_sepConj]
  refine sepExists_elim (fun g' => ?_)
  rw [sepConj_pure_left_comm, sepConj_assoc, sepConj_assoc]
  refine pure_elim (fun hg' => ?_)
  rw [← sepConj_assoc]
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (hT q hq g' hg')))) ?_
  rw [sepConj_pure_left_comm, sepConj_assoc, sepConj_assoc]
  refine pure_elim (fun htl => ?_)
  unfold FrontOutT
  refine entails_trans ?_ (sepExists_intro
    ({ q with σ0 := tier q.σ0, g0 := g' } : FrontGhost I))
  refine Entails.pure_right ⟨⟨q.σ0, h1, TL.ok (Wof a) (Bf a) q.σ0 q.g0 g' hg', rfl⟩, h2, h3, h4,
    fun r hr => TL.live (Wof a) (Bf a) q.σ0 q.g0 g' q.rs r hg' ⟨_, _, h1⟩ hres hr (h5 r hr),
    TL.lo (Wof a) (Bf a) q.σ0 q.g0 g' (lof a) hg' h6, h7, h8, htl⟩ ?_
  simp only [Cells]
  exact Entails.of_eq (by ac_rfl)

/-- The full map's `ct_post` is the instance at `tierLaw_full`: the same statement as `tiers_post_full`. -/
example (Tl : I.P.St → I.G → Prop) (Lv : I.P.St → I.G → I.P.Rec → Prop)
    (hlv : ∀ σ g rs r, (∃ b pb, I.P.front b pb = .ok (σ, rs)) → r ∈ rs → I.Live σ r → Lv σ g r)
    (hfull : ∀ S B σ g, (TI.tw S B σ g).small = 0)
    (hT : ∀ (a : CallArgs) (q : FrontGhost I), frontPure I a.b a.pb (Wof a) (Bf a) (lof a) q →
      I.V (Wof a) (Bf a) q.σ0 q.g0 ⊢ ⌜Tl q.σ0 q.g0⌝ ∗ I.V (Wof a) (Bf a) q.σ0 q.g0)
    (a : CallArgs) (e e' : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    (tiersC I TI Bf lof).post a e e' ∗ emp ⊢
      FrontOutT I (fun σ => σ) (fun _ => True) Lv Tl a.b a.pb (Wof a) (Bf a) (lof a) e ∗ anyHeap :=
  tiers_post I TI Bf lof (tierLaw_full I TI hfull Lv hlv) Tl a
    (fun q hq g' hg' => by obtain rfl : g' = q.g0 := hg'; exact hT a q hq) e e' hS

end ConLecheX86.Prove.F9.ClCheckCap
