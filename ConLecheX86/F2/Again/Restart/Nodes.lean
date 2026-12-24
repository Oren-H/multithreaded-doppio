import ConLecheX86.F2.Again.Restart.Areas
import ConLecheX86.F2.Again.Restart.Facts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Restart

/-- The store's words but for the top's. -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
  ((S + 128#64) ↦₆₄ img.tapp.base) ∗ ((S + 136#64) ↦₆₄ BitVec.ofNat 64 ((img.tapp.n - 1) * 4)) ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 img.tapp.near) ∗
  ((S + 152#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.limit - img.tapp.count)) ∗ ((S + 160#64) ↦₆₄ BitVec.ofNat 64 img.tapp.limit) ∗
  ((S + 2304#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.n - 1)) ∗ ((S + 2320#64) ↦₆₄ BitVec.ofNat 64 img.tapp.limit) ∗ ((S + 2360#64) ↦₃₂ 0xF000#32) ∗
  ((S + 192#64) ↦₆₄ img.tlam.base) ∗ ((S + 200#64) ↦₆₄ BitVec.ofNat 64 ((img.tlam.n - 1) * 4)) ∗ ((S + 208#64) ↦₆₄ BitVec.ofNat 64 img.tlam.near) ∗
  ((S + 216#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.limit - img.tlam.count)) ∗ ((S + 224#64) ↦₆₄ BitVec.ofNat 64 img.tlam.limit) ∗
  ((S + 2328#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.n - 1)) ∗ ((S + 2336#64) ↦₆₄ BitVec.ofNat 64 img.tlam.n) ∗
  ((S + 256#64) ↦₆₄ img.tpi.base) ∗ ((S + 264#64) ↦₆₄ BitVec.ofNat 64 ((img.tpi.n - 1) * 4)) ∗ ((S + 272#64) ↦₆₄ BitVec.ofNat 64 img.tpi.near) ∗
  ((S + 280#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.limit - img.tpi.count)) ∗ ((S + 288#64) ↦₆₄ BitVec.ofNat 64 img.tpi.limit) ∗
  ((S + 2344#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.n - 1)) ∗ ((S + 2352#64) ↦₆₄ BitVec.ofNat 64 img.tpi.n)

theorem storeWords_top (S : BitVec 64) (img : StoreImg2) : StoreWords S img = ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ StoreRest S img := rfl

theorem tierCells_eq (S : BitVec 64) (P sb : Nat) : TierCells S P sb = ((S + 2104#64) ↦₆₄ BitVec.ofNat 64 P) ∗ ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 sb) := rfl

variable [XHost]

/-- Two ghost values under a pure fact in the memory a call hands back, opened. -/
theorem wpS_openPost {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {φ : α → β → Prop} {C : α → β → SepProp} {A D F : SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ (D ∗ (C a b ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ (D ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)))) := by
  rintro m ⟨g, hg, hm⟩
  simp only [sepExists_sepConj, sepConj_sepExists] at hg
  obtain ⟨a, b, hg⟩ := hg
  simp only [] at hg
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hg
  exact h a b hg.1 m ⟨g, hg.2, hm⟩

/-- The memory that `cap_unresolve` is lent, at named places. -/
theorem unresolve_pre {S B : BitVec 64} {z : List (BitVec 32)} (hz : z = List.replicate 65536 0#32) (x : UrArgs) (t : MachineData) (h14 : t.regs.r14.toBitVec = S)
    (h15 : t.regs.r15.toBitVec = B) :
    capUnresolveC.pre x t = (X86WP.Heap.pointsToWords32 B x.us) ∗ ((S + 2104#64) ↦₆₄ BitVec.ofNat 64 x.P) ∗ BvarCells S ⟨x.tb, z⟩ := by
  subst h14; subst h15; subst hz; rfl

/-- What the two calls and the way back ask, collected. -/
structure NodesOK (S B : BitVec 64) (ws : List (BitVec 64)) (st : Store) (img0 : StoreImg2) (g0 : GenImg) (img : StoreImg2) (g : GenImg) (tb p0 s0 : BitVec 64) : Prop where
  len : ws.length = 512
  p0 : ws.getD 263 0#64 = p0
  s0 : ws.getD 256 0#64 = s0
  ok : GenImgsOK2 st img0 g0
  zero : ZeroOK2 img0 g0
  tiled : TiledTo2 st img0.us st.top
  top : st.top ≤ img0.us.length
  small : img0.us.length ≤ 2 ^ 32
  marks : ConLecheX86.F2.Compose.FrPost.FrontMarked.FrontMarks st
  halves : HalvesZero st img0.us
  same : SameBut st st.top img0.us img.us
  app : SameHot img0.tapp img.tapp
  lam : SameHot img0.tlam img.tlam
  pi : SameHot img0.tpi img.tpi
  gen : SameGen g0 g
  wrS : WrOK S 4096
  rdC : RdOK (S + 57737216#64) 4096
  wrT : WrOK tb 262144
  acc : StoreAcc2 B S img0
  wrB : WrOK B (4 * img0.us.length)
  accG : GenAcc g0

/-- The memory behind the calls of the zero leaf, but for a callee's return cell: the caller's return cell, the stack below, the state block's words, the copy, the table of the bound variables, the units and
the slots, and the rest. -/
def NodesMem (S B : BitVec 64) (ws : List (BitVec 64)) (img0 : StoreImg2) (g0 : GenImg) (tb p s : BitVec 64) (bv : List (BitVec 32)) (A G : SepProp) : SepProp :=
  ((S + 2144#64) ↦₆₄ B) ∗ ((S + 2104#64) ↦₆₄ p) ∗ ((S + 2048#64) ↦₆₄ s) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ StoreWords S img0 ∗ GenWords S g0 ∗ BvarCells S ⟨tb, bv⟩ ∗ A ∗ G

omit [XHost] in
/-- No cell holds the floor. -/
theorem nodesMem_wide (S B : BitVec 64) (ws : List (BitVec 64)) (st : Store) (img0 : StoreImg2) (g0 : GenImg) (tb p s : BitVec 64) (bv : List (BitVec 32)) (A G : SepProp) :
    NodesMem S B ws (wide st img0) g0 tb p s bv A G = NodesMem S B ws img0 g0 tb p s bv A G := rfl

omit [XHost] in
theorem nodesMem_unwide (S B : BitVec 64) (ws : List (BitVec 64)) (img0 img : StoreImg2) (g : GenImg) (tb p s : BitVec 64) (bv : List (BitVec 32)) (X G : SepProp) :
    NodesMem S B ws (unwide img0 img) g tb p s bv (StoreArrays B (unwide img0 img) ∗ X) G = NodesMem S B ws img g tb p s bv (StoreArrays B img ∗ X) G := rfl

set_option maxHeartbeats 1000000 in
theorem zF_walk {j : Nat} (hk : XInfixAt zF j) (hu : capUnresolveC.Meets 0 (Kraken.Labels.label! "cap_unresolve"))
    (hr : capRehashC2.Meets 16 (Kraken.Labels.label! "cap_rehash")) {T : MachineState → Prop}
    {E : Int64 → MachineData → Prop} {t s : MachineData} {ra : Int64} (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S B : BitVec 64}
    (h14 : t.regs.r14.toBitVec = S) (h15 : t.regs.r15.toBitVec = B) {ws : List (BitVec 64)} {st : Store} {img0 img : StoreImg2} {g0 g : GenImg} {tb p0 s0 : BitVec 64}
    (H : NodesOK S B ws st img0 g0 img g tb p0 s0) {G : SepProp}
    (h : ∀ (s' : MachineData) (img' : StoreImg2) (g' : GenImg) (bv : List (BitVec 32)), s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → s'.df = false →
      Kraken.X64.SysV.SavedRegs t s' →
      (GenImgsOK2 st img' g' ∧ Grow2 img0 img' ∧ (∀ j, st.top ≤ j → img'.us.getD j 0 = img.us.getD j 0) ∧ SameHot img0.tapp img'.tapp ∧ SameHot img0.tlam img'.tlam ∧
        SameHot img0.tpi img'.tpi ∧ SameGen g0 g' ∧ img'.top = img0.top ∧ img'.limit = img0.limit ∧ BvarOK st ⟨tb, bv⟩) →
      s'.dmem ⊨ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗
        NodesMem S B ws img' g' tb p0 s0 bv (StoreArrays B img' ∗ (g'.base ↦₆₄* g'.slots)) G) → T ⟨s', ra⟩) :
    wpS [] (fun s' => Runs (Host.addrOf j) s' T) E s
      (Satisfies (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗
        NodesMem S B ws img0 g0 tb p0 s0 (List.replicate 65536 0#32) (StoreArrays B img ∗ (g.base ↦₆₄* g.slots)) G))) := by
  have hrS : s.regs.r14.toBitVec = S := hs.r14.trans h14
  have hwf := H.ok.1.wf2
  have htop : img0.top = st.top := H.ok.1.top
  have h2 := hwf.top_two
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [hrS]; exact H.wrS
  have hwR : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hw
  have hsp := hs.rsp
  have hret : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by
    rw [hsp, show t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hcell : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrc : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hstk0 : StackAt 0 (t.regs.rsp.toBitVec - 16#64) :=
    ⟨hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), hstk.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  have hstk16 : StackAt 16 (t.regs.rsp.toBitVec - 16#64) :=
    ⟨hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), hstk.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  have hl := H.len
  subst hrS
  have hCe : ∃ C, C = s.regs.r14.toBitVec + 57737216#64 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := hCe
  unfold NodesMem at h ⊢
  obtain ⟨z0, hz0⟩ : ∃ z : List (BitVec 32), z = List.replicate 65536 0#32 := ⟨_, rfl⟩
  rw [← hz0]
  rw [← hC] at h ⊢
  obtain ⟨K, hK⟩ : ∃ K : SepProp, K = (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗ (C ↦₆₄* ws) ∗ StoreRest s.regs.r14.toBitVec img0 ∗ GenWords s.regs.r14.toBitVec g0 ∗
      BvarCells s.regs.r14.toBitVec ⟨tb, z0⟩ ∗ X86WP.Heap.pointsToWords32 B img.us ∗ HotSlots img ∗ (g.base ↦₆₄* g.slots) ∗ G) := ⟨_, rfl⟩
  refine wpS_conseq (M' := Satisfies (((s.regs.r14.toBitVec + 2144#64) ↦₆₄ B) ∗ ((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 st.top) ∗
    ((s.regs.r14.toBitVec + 2104#64) ↦₆₄ p0) ∗ ((s.regs.r14.toBitVec + 2048#64) ↦₆₄ s0) ∗ K))
    (fun m hm => Satisfies.mono (Entails.of_eq ?_) hm) ?_
  · rw [storeWords_top, storeArrays_eq, htop, hK]; ac_rfl
  xrun hk
  obtain ⟨F1, hF1⟩ : ∃ F : SepProp, F = (((s.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 st.top) ∗ ((s.regs.r14.toBitVec + 2144#64) ↦₆₄ B) ∗
      ((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 st.top) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗ (C ↦₆₄* ws) ∗ StoreRest s.regs.r14.toBitVec img0 ∗ GenWords s.regs.r14.toBitVec g0 ∗
      HotSlots img ∗ (g.base ↦₆₄* g.slots) ∗ G) := ⟨_, rfl⟩
  xcallHe hu with (⟨st, img0.us, img.us, st.top, tb⟩ : UrArgs) (frame := FU)
  case FU => exact F1
  case hd => exact Nat.zero_le _
  case hmem =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion _ 0 ∗ (capUnresolveC.pre _ _ ∗ F1))
    rw [unresolve_pre hz0 (S := s.regs.r14.toBitVec) (B := B) ⟨st, img0.us, img.us, st.top, tb⟩ _ ?_ ?_, hcell, memRegion_zero, emp_sepConj, hK, hF1]
    · xent
    · rfl
    · rfl
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hs.df
  case hargs => exact ⟨hwf, H.ok.1.arena, H.ok.2.2, H.tiled, rfl, H.top, H.small, H.marks, H.halves, H.same⟩
  case hacc => exact ⟨H.wrB, H.wrT, hwR⟩
  case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 8#64); rw [hcell]; exact hstk0
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
  intro s1 _
  refine wpS_openPost (fun us bv hus => ?_)
  obtain ⟨hulen, hulow, huhigh, hbv⟩ := hus
  have hsame := sameNodesR (st := st) (img := img) (g := g) hulen hulow H.app H.lam H.pi H.gen
  obtain ⟨F2, hF2⟩ : ∃ F : SepProp, F = (((s.regs.r14.toBitVec + 2144#64) ↦₆₄ B) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (C ↦₆₄* ws) ∗
      BvarCells s.regs.r14.toBitVec ⟨tb, bv⟩ ∗ G) := ⟨_, rfl⟩
  xcallHe hr with ({ st := st, st' := cutTo st st.top, img := imgR img0 img us, g := genR g0 g, P := st.top, sb := st.top } : Args2) (frame := FR)
  case FR => exact F2
  case hd => decide
  case hmem =>
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion _ 0 ∗ (((X86WP.Heap.pointsToWords32 B us) ∗ ((s.regs.r14.toBitVec + 2104#64) ↦₆₄ BitVec.ofNat 64 st.top) ∗
      BvarCells s.regs.r14.toBitVec ⟨tb, bv⟩) ∗ F1)) ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16) 16 ∗
        ((StoreCells2 B s.regs.r14.toBitVec (imgR img0 img us) ∗ GenCells s.regs.r14.toBitVec (genR g0 g) ∗ TierCells s.regs.r14.toBitVec st.top st.top) ∗ F2))
    rw [hcell, show t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, emp_sepConj, hF1, hF2, storeCells2_words, genCells_words, tierCells_eq,
      storeWords_imgR, genWords_genR, storeWords_top, htop, storeArrays_eq, hotSlots_imgR us H.app H.lam H.pi, H.gen.base]
    show _ ⊢ memRegion _ 8 ∗ (memRegion _ 16 ∗ ((((((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 st.top) ∗ StoreRest s.regs.r14.toBitVec img0) ∗
      ((X86WP.Heap.pointsToWords32 B us) ∗ HotSlots (imgR img0 img us))) ∗ (GenWords s.regs.r14.toBitVec g0 ∗ (g0.base ↦₆₄* g.slots)) ∗ _) ∗ _))
    exact Entails.of_eq (by ac_rfl)
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    exact rehash_again_args _ _ _ _ H.ok hsame H.zero H.tiled (Nat.le_refl _) (Nat.lt_of_le_of_lt (Nat.le_trans H.top H.small) (by decide)) (cutAt_top hwf)
  case hacc => exact ⟨H.acc.of_geom hulen ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, H.accG⟩
  case hstk => show StackAt 16 (s.regs.rsp.toBitVec - 8#64); rw [hcell]; exact hstk16
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
  intro s2 _
  refine wpS_openPost (fun img' g' hpost => ?_)
  have hfacts := restart_facts H.ok H.tiled H.halves hulen hulow huhigh H.app H.lam H.pi H.gen hpost
  obtain ⟨K3, hK3⟩ : ∃ F : SepProp, F = (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗ ((s.regs.r14.toBitVec + 2144#64) ↦₆₄ B) ∗
      BvarCells s.regs.r14.toBitVec ⟨tb, bv⟩ ∗ StoreCells2 B s.regs.r14.toBitVec img' ∗ GenCells s.regs.r14.toBitVec g' ∗ G) := ⟨_, rfl⟩
  refine wpS_conseq (M' := Satisfies (((s.regs.r14.toBitVec + 2104#64) ↦₆₄ BitVec.ofNat 64 st.top) ∗ ((s.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 st.top) ∗ (C ↦₆₄* ws) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ K3)) (fun m hm => Satisfies.mono ?_ hm) ?_
  · show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16) 16 ∗
        ((StoreCells2 B s.regs.r14.toBitVec img' ∗ GenCells s.regs.r14.toBitVec g' ∗ TierCells s.regs.r14.toBitVec st.top st.top) ∗ F2)) ⊢ _
    rw [hcell, show t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hF2, hK3, tierCells_eq, ← hrc]
    exact Entails.of_eq (by ac_rfl)
  have o1 : (s.regs.r14.toBitVec + 57739320#64 - C).toNat = 2104 := by rw [hC]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have o2 : (s.regs.r14.toBitVec + 57739264#64 - C).toNat = 2048 := by rw [hC]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrC : RdOK C 4096 := by rw [hC]; exact H.rdC
  have c1 : RdOK (s.regs.r14.toBitVec + 57739320#64) 8 := hrC.within (by rw [o1]; lia)
  have c2 : RdOK (s.regs.r14.toBitVec + 57739264#64) 8 := hrC.within (by rw [o2]; lia)
  xrun hk
  intro m hm
  refine Runs.done (h _ img' g' bv ?_ ?_ ?_ ?_ ?_)
  · show s.regs.rsp.toBitVec + 16#64 = _
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rfl
  · obtain ⟨e1, e2, e3, e4, e5, -⟩ := hs.saved
    exact ⟨e1, e2, e3, e4, e5, by rw [← h15]⟩
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hfacts
    exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, hbv⟩
  · show m ⊨ _
    rw [o1, o2, show 2104 / 8 = 263 from rfl, show 2048 / 8 = 256 from rfl, H.p0, H.s0, hK3, ← hrc, storeCells2_words, genCells_words] at hm
    xsep hm

end ConLecheX86.F2.Again.Restart
