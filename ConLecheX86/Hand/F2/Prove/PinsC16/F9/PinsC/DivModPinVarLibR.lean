import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinVarLib
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

open X86WP (XHost)

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.Prove.Env

open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Model.Arms

open_if_ns ConLecheX86.F2.Prove.F9.Arms

open ConLecheX86.Prove.Exit (GiveUpAt)

open ConLecheX86.Prove.Walk (MemoOK StampsLe clearStamps aWords)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinVar

noncomputable section

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

section Call

variable [XHost] (A : ArmsIR)

theorem wpS_call_pvR {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    {T : Tables2} {W : BitVec 64} (hV : PinsVIR A T W) {dPV : Nat}
    (hPV : F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_variant").toBitVec)
    {S B lo : BitVec 64} {σ : DS A.C} {g : A.G} {v D : Nat} {Fr : SepProp}
    (hlo : A.LoOK g lo) (hroom : 8 + dPV ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (A.V S B σ g ∗ Fr))
    (h14 : s.regs.r14.toBitVec = S) (h15 : s.regs.r15.toBitVec = B) (hdi : s.regs.rdi.toBitVec.toNat = v)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hacc : A.Acc S B)
    (hstk : StackAt dPV (s.regs.get64 .rsp - 8))
    (hret : ∀ (s' : MachineData) (r : Option Pins.PinSetH) (st' : Store) (ps' : Pins.PinSt) (gA : A.G),
      Pins.pnVariantF2 σ.inl.1 σ.inl.2 v (stOR A σ) σ.pst = .ok (r, st', ps') →
      ConLecheX86.Prove.PinsC16.VarRes W v r (afterCall s s').regs.rax.toBitVec →
      A.Grows σ g (withPinR A σ st' ps') gA → A.fv (withPinR A σ st' ps') gA = A.fv σ g → A.LoOK gA lo →
      PinsDSOKR A σ →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗
        (A.V S B (withPinR A σ st' ps') gA ∗ Fr))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ Fr) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_held (V := A.V S B σ g) (Rest := memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ Fr)
    (entails_trans hmem (Entails.of_eq (by ac_rfl))) (fun hH => ?_)
  obtain ⟨x, F, hent, hst, hps, han, hlz, hk, hW, hok, hpins, hacc', hclose⟩ := hV.pv S B σ g lo v hlo hH
  have e14 : ∀ ra : Int64, (callEntry s ra).noMem.regs.r14.toBitVec = S := fun _ => h14
  have e15 : ∀ ra : Int64, (callEntry s ra).noMem.regs.r15.toBitVec = B := fun _ => h15
  refine wpS_callR' htgt hPV (x := x) (F := F ∗ Fr) hroom hD ?_ hal hdf ?_ ?_ ?_ ?_ hstk
  · refine SepProp.entails_trans hmem (sepConj_mono_right ?_)
    rw [pvCells_preE, e14, e15, ← sepConj_assoc]
    exact sepConj_mono_left hent
  · exact ⟨by rw [hk]; exact hdi, hok⟩
  · intro s' _ m hm
    obtain ⟨hh, ⟨h1, h23, hd, rfl, hr1, ⟨h21, h22, hd2, rfl, hpost, hFF⟩⟩, hmatch⟩ := hm
    obtain ⟨st', w', ps', recs', pb', g', hpc⟩ := hpost
    dsimp only at hpc
    rw [pure_sepConj] at hpc
    obtain ⟨⟨⟨r, hpn, hvr⟩, hso, hse, hwg, _, hpo, hpb, hdo, hdk, hfr, hgeo, hpz⟩, hC⟩ := hpc
    have hpn' : Pins.pnVariantF2 x.anonH x.lzH v x.st x.ps = .ok (r, st', ps') := by rw [← hk]; exact hpn
    obtain ⟨gA, hcl, hgr, hfv, hloA⟩ := hclose st' w' ps' recs' pb' g' r hpn'
      ⟨hso, hpo, hpb, hok.2.2.2.1, hdo, hse⟩ hwg hdk hfr hgeo hpz
    have hpnσ : Pins.pnVariantF2 σ.inl.1 σ.inl.2 v (stOR A σ) σ.pst = .ok (r, st', ps') := by
      rw [← han, ← hlz, ← hst, ← hps]; exact hpn'
    have hvr' : ConLecheX86.Prove.PinsC16.VarRes W v r (afterCall s s').regs.rax.toBitVec := by
      rw [← hW, ← hk]; exact hvr
    refine hret s' r st' ps' gA hpnσ hvr' hgr hfv hloA hpins m ?_
    have hC' : (PVCells S B (pvAfter x st' w' ps' recs' pb' g')).holds h21 := by
      rw [← e14 0, ← e15 0]; exact hC
    have hAV : (A.V S B (withPinR A σ st' ps') gA ∗ Fr).holds (h21.union h22) := by
      obtain ⟨hF1, hF2, hdF, hu, hFh, hFrh⟩ := hFF
      subst hu
      have hd' := (X86WP.Heap.Heap.disjoint_union_right hdF).mp hd2
      refine ⟨h21.union hF1, hF2, ?_, ?_, hcl _ ⟨h21, hF1, hd'.1, rfl, hC', hFh⟩, hFrh⟩
      · exact (X86WP.Heap.Heap.disjoint_union_left hd'.1).mpr ⟨hd'.2, hdF⟩
      · exact (X86WP.Heap.Heap.union_assoc _ _ _).symm
    exact ⟨_, ⟨h1, h21.union h22, hd, rfl, hr1, hAV⟩, hmatch⟩
  · intro ra a' s' hends hsat
    refine hend ra a' s' hends (SepProp.Satisfies.mono ?_ hsat)
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  · have := hacc' hacc
    have f14 : (callEntry s 0).regs.r14.toBitVec = S := h14
    have f15 : (callEntry s 0).regs.r15.toBitVec = B := h15
    show F2.Prove.PinsC16.pnVariantC.acc x (callEntry s 0).noMem
    simp only [F2.Prove.PinsC16.pnVariantC, MachineData.noMem, f14, f15]
    exact this

end Call

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinVar
