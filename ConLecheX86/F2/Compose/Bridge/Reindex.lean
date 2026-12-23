import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.Compose.Bridge.LeafAbsA
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F5.HasLooseBVarK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.Reindex

variable [XHost]

theorem rmC_reindex_rep {V : ConLecheX86.F2.Prove.F7.KView} {α α' β : Type} (sig : KSig α β) (sig' : KSig α' β)
    (m : α → EnvV → Bool → RM β) (m' : α' → EnvV → Bool → RM β) {n d : Nat} {l : Int64} (f : α' → α)
    (hregs : ∀ fe (k : ConLecheX86.F2.Prove.F7.KImg V) σ x t, ConLecheX86.F2.Prove.F7.KRep V fe k σ →
      sig'.regs σ x t → sig.regs σ (f x) t)
    (hres : ∀ v σ s, sig.res v σ s → sig'.res v σ s)
    (hxcells : ∀ x, sig'.xcells x = sig.xcells (f x))
    (hxacc : ∀ x, sig'.xacc x → sig.xacc (f x))
    (hneed : sig.need ≤ sig'.need)
    (hm : ∀ x fe e, m' x fe e = m (f x) fe e)
    (h : (ConLecheX86.F2.Prove.F7.rmC V sig m n).Meets d l) :
    (ConLecheX86.F2.Prove.F7.rmC V sig' m' n).Meets d l := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hregs', hrep, hn, htop, hslack, hneed'⟩ := hargs
  obtain ⟨hkacc, hxacc', hsa⟩ := hacc
  refine ⟨{ y with a := f y.a }, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig'.xcells y.a ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    rw [hxcells]
    simp only [SepProp.sepConj_emp]
    exact entails_refl _
  · exact ⟨h14, h15, hregs _ _ _ _ _ hrep hregs', hrep, hn, htop, hslack, Nat.le_trans
      (Nat.add_le_add_left hneed _) hneed'⟩
  · exact ⟨hkacc, hxacc _ hxacc', hsa⟩
  · intro s
    show (∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : ConLecheX86.F2.Prove.F7.KImg V, ∃∗ φ' : Nat,
        ⌜m (f y.a) y.fe y.e y.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ ConLecheX86.F2.Prove.F7.KRep V y.fe x' σ' ∧
          ConLecheX86.F2.Prove.F7.KGeom V y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
        (KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ sig.xcells (f y.a) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗ emp ⊢ _
    rw [SepProp.sepConj_emp]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => ?_
    refine pure_elim fun ⟨hrun, hr, hk', hg', hext, hφ', hext_pk⟩ => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' ?_)))
    rw [hxcells]
    exact SepProp.pure_intro ⟨by rw [hm]; exact hrun, hres _ _ _ hr, hk', hg', hext, hφ', hext_pk⟩
  · intro _ _; trivial
  · intro _ _ he; exact he

/-- **`abs_range` in G4's form from the leaf form**: the same contract over a record with the same four
fields. -/
theorem g4AbsRangeK_of_leaf {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {l : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets d l) :
    (ConLecheX86.F2.Prove.F11.G4.absRangeK T nd).Meets d l := by
  unfold ConLecheX86.F2.Prove.F11.G4.absRangeK
  unfold ConLecheX86.F2.Prove.F11.Leaf.absRangeK at h
  refine ConLecheX86.F2.Compose.Bridge.B70.rmC_reindex _ _ _ _ (fun x => ⟨x.e, x.d, x.k, x.c⟩) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ hr; exact hr
  · intro _ _ _ hr; exact hr
  · intro _; rfl
  · intro _ hx; exact hx
  · exact Nat.le_refl _
  · intro _ _ _; rfl

theorem hasLooseBVarInK_of_hlbInKV {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {l : Int64}
    (h : (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets d l) :
    (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nd).Meets d l := by
  unfold ConLecheX86.F2.Prove.F11.hasLooseBVarInK
  unfold ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV at h
  refine rmC_reindex_rep _ _ _ _ (fun x => ⟨x.d, x.w, x.e⟩) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ _ hrep hr
    exact ⟨hr.1, hr.2.1, hr.2.2.1, ConLecheX86.Compose.Bridge.LeafAbsA.liveE_decodes hrep.1.wf hr.2.2.2⟩
  · intro _ _ _ hr; exact hr
  · intro _; rfl
  · intro _ hx; exact hx
  · exact Nat.le_refl _
  · intro _ _ _; rfl

theorem hlbInK_of_hlbInKV {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {l : Int64}
    (h : (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets d l) :
    (ConLecheX86.F2.Prove.F11.hlbInK T nd).Meets d l := by
  unfold ConLecheX86.F2.Prove.F11.hlbInK
  unfold ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV at h
  refine rmC_reindex_rep _ _ _ _ (fun x => ⟨x.d, x.w, x.e⟩) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ _ hrep hr
    exact ⟨hr.1, hr.2.1, hr.2.2.1, ConLecheX86.Compose.Bridge.LeafAbsA.liveE_decodes hrep.1.wf hr.2.2.2⟩
  · intro _ _ _ hr; exact hr
  · intro _; rfl
  · intro _ hx; exact hx
  · exact Nat.le_refl _
  · intro _ _ _; rfl

end ConLecheX86.F2.Compose.Bridge.Reindex
