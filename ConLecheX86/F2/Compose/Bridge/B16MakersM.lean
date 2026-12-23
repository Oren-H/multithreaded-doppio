import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
import ConLecheX86.Compose.Bridge.MakerLListX
import ConLecheX86.Prove.Store.MkLListLemmas
import AsmRead
import ConLecheX86.Compose.Bridge.MentAnyI
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.M2c.Forms
import ConLecheX86.F2.Prove.Store.MkLListROC2
import ConLecheX86.F2.Prove.Store.MkLListRO2
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.G4MkSort
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Compose.Bridge.B16MakersM

section B16part
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Compose.Bridge.WalkFuelK (meets_refine_res ent_of_eq storeRest)
open ConLecheX86.F2.Compose.Bridge.RfvK (keptOf)
open ConLecheX86.F2.Compose.Bridge.RfvKM (keptOK_walkM kept_walkLenM kept_stampsM)

variable {L2 : ConLecheX86.Model.Lim2}

variable [XHost]

end B16part

section M2cpart
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

variable {L2 : ConLecheX86.Model.Lim2}

variable [XHost]

end M2cpart

section MkLListpart
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.MentAnyI (hsRO_facts hsRO_elim hsRO_intro)

variable {L2 : ConLecheX86.Model.Lim2}

variable [XHost]

theorem mkLListK_g4_of_mkLListCRM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLListRO.mkLListCR.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkLListK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } :=
    ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t m _R hargs hacc hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hdec⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  obtain ⟨vs, hvs, hrd⟩ := hsRO_facts
    (P := (ConLecheX86.F2.Prove.F11.G4.mkLListK ⟨_, K, I, I_eq, cn⟩ nd).pre y t.noMem) (L := y.a.ptr)
    (hs := y.a.us)
    (Q := ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B y.x ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    (by
      simp only [ConLecheX86.F2.Prove.F11.G4.mkLListK, ConLecheX86.F2.Prove.F7.rmC]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)) hm
  have hlt : ∀ u ∈ y.a.us, u < 2 ^ 32 := by
    intro u hu
    rw [← hvs] at hu
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
    exact v.isLt
  have hlen : vs.length = y.a.us.length := by rw [← hvs, List.length_map]
  rw [hlen] at hrd
  have hmap : (ConLecheX86.Prove.F11.Leaf.u32s y.a.us).map (·.toNat) = y.a.us :=
    ConLecheX86.Compose.Bridge.LeafMakersA.u32s_toNat _ hlt
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, ConLecheX86.Prove.F11.Leaf.u32s y.a.us⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  ·
    simp only [ConLecheX86.F2.Prove.F11.G4.mkLListK, ConLecheX86.F2.Prove.F7.rmC]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (hsRO_elim _ _)))) ?_
    show _ ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
      GenCells t.regs.r14.toBitVec y.x.tv.gen ∗
      (t.regs.rdi.toBitVec ↦₃₂ᵣ* ConLecheX86.Prove.F11.Leaf.u32s y.a.us)) ∗ _
    rw [h14, h15, hdi]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
      (y.a.ptr ↦₃₂ᵣ* ConLecheX86.Prove.F11.Leaf.u32s y.a.us) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  ·
    refine ⟨⟨hso, hgen, hpay⟩, ?_, ?_⟩
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      show (y.σ.store.decodeL (BitVec.ofNat 32 w).toNat).isSome
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt w hw)]
      exact hdec w hw
    · show t.regs.rsi.toBitVec.toNat = (y.a.us.map (BitVec.ofNat 32)).length
      rw [List.length_map]
      exact hsi
  ·
    refine ⟨?_, hga, ?_⟩
    · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
      rw [h14, h15]
      exact hsa
    · show RdOK t.regs.rdi.toBitVec (4 * (y.a.us.map (BitVec.ofNat 32)).length)
      rw [hdi, List.length_map]
      exact hrd
  ·
    intro s
    show (GenMadePost2 _ _ _ [] _ _ s ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc]
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, _hf, _hpad⟩ => ?_
    rw [hmap] at hm
    have hm' : y.σ.store.internC2 (.ls y.a.us) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_internC2 hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.MakerKnot.storeStep_of_internC2 hso hm'
        (fun w hw => by
          unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw
          split at hw <;> simp [ConLecheX86.Prove.F7.cacheWords] at hw)
        hgr hso'.wf
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_,
      ⟨rfl, ConLecheX86.F2.Compose.Bridge.LeafMakersA.liveLs_of_internC2 hso.wf hso'.wf hm'⟩,
      ⟨hso', ⟨ConLecheX86.F2.Compose.Bridge.MakerKnot.bvarOK_of_internC2 hso.wf hbv (fun _ e => by cases e) hm',
          hgo', hpo'⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (hsRO_intro hlt hrd))))
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
        (y.a.ptr ↦₃₂ᵣ* ConLecheX86.Prove.F11.Leaf.u32s y.a.us) ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
      rw [h14, h15, hdi]
      xentU
    · exact ConLecheX86.F2.Compose.Bridge.LeafMakersA.intern_atC2 hst hset hm'

theorem mkLListK_g4_of_textM {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k)
    (hvar : ConLecheX86.Hand.Prove.Store.GenVarLs.genVarLsC.Meets 0 (Kraken.Labels.label! "st_gen_var_ls"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G4.mkLListK T nd).Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  ConLecheX86.F2.Compose.Bridge.B16MakersM.mkLListK_g4_of_mkLListCRM M L T hV (ConLecheX86.F2.Prove.Store.MkLListRO.st_mk_llist_meets_ro_f2 hk hvar) nd

end MkLListpart

section MkSortpart

variable [XHost]

end MkSortpart

end ConLecheX86.F2.Compose.Bridge.B16MakersM

/-! The kernel's axiom answer for each of the six. -/
