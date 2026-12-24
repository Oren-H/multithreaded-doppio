import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTstr2
import ConLecheX86.F2.FlushCone.Cap16.MovedArm
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.Roots.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Store.GenByteMakersVC
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoTstr

open ConLecheX86.Prove.Cap16 (KeepsBelow SrcAgree O_SCR_BASE)
open ConLecheX86.Prove.Cap16.GoCuts (GoCut)
open ConLecheX86.F2.Prove.Cap16 (GoArgs GoArgs.cells goBelow Promoted ScratchOK ScratchAcc)
open ConLecheX86.F2.Prove.Cap16.GoTable (code cuts LoopCuts BodyMem OutMem GoDone BodyRegs)
open ConLecheX86.F2.Flush.Promote (CacheZero2 ScratchCells2)

/-! ## Arithmetic, memory and model facts of the arm -/

theorem and_m16 (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

theorem rnd_eq (len : Nat) (hl : len < 2 ^ 35) :
    (BitVec.ofNat 64 len + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (16 * ((len + 15) / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_m16]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
  exact h

theorem src_off (B r : BitVec 64) : (B + r * 4#64 + 16#64 - B) = r * 4#64 + 16#64 := by
  rw [BitVec.add_assoc, bv_add_sub_cancel_left]

theorem sat_expure {α : Type} {φ : α → Prop} {Q : α → SepProp} {m : Mem 64}
    (hm : m ⊨ ∃∗ a, ⌜φ a⌝ ∗ Q a) : ∃ a, φ a ∧ m ⊨ Q a := by
  obtain ⟨h, ⟨a, hh⟩, hk⟩ := hm
  have hh' : (⌜φ a⌝ ∗ Q a).holds h := hh
  rw [pure_sepConj] at hh'
  exact ⟨a, hh'.1, h, hh'.2, hk⟩

theorem sat_expure3 {α β γ : Type} {φ : α → β → γ → Prop} {Q : α → β → γ → SepProp} {m : Mem 64}
    (hm : m ⊨ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ Q a b c) : ∃ a b c, φ a b c ∧ m ⊨ Q a b c := by
  obtain ⟨h, ⟨a, b, c, hh⟩, hk⟩ := hm
  have hh' : (⌜φ a b c⌝ ∗ Q a b c).holds h := hh
  rw [pure_sepConj] at hh'
  exact ⟨a, b, c, hh'.1, h, hh'.2, hk⟩

/-- The pure part and the three witnesses of a `∃∗`-factor, opened (the factor second of a pair). -/
theorem sat_open3o {α β γ : Type} {A B O F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c)) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ ((O ∗ C a b c) ∗ F) := by
  have e : (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c)) ∗ F)) =
      ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ (A ∗ B ∗ (O ∗ F))) := by ac_rfl
  rw [e] at hm
  simp only [sepExists_sepConj] at hm
  have hm' : m ⊨ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ (C a b c ∗ (A ∗ B ∗ (O ∗ F))) := by
    simp only [sepConj_assoc] at hm; exact hm
  obtain ⟨a, b, c, hφ, hm2⟩ := sat_expure3 hm'
  exact ⟨a, b, c, hφ, Satisfies.mono (Entails.of_eq (by ac_rfl)) hm2⟩

/-- A `∃∗`-factor with its pure part, closed from witnesses. -/
theorem sat_close4 {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    {m : Mem 64} (a : α) (b : β) (c : γ) (d : δ) (hφ : φ a b c d) (hm : m ⊨ A ∗ B ∗ (C a b c d ∗ F)) :
    m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F) :=
  Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (fun h hh => ⟨a, b, c, d, (pure_intro hφ) h hh⟩)))) hm

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

theorem internB_lt32 {st st' : Store} {x : ByteArray} {h' : Nat} (hwf : st.WF2)
    (hi : st.internBC2 x = some (h', st')) : h' < 2 ^ 32 := by
  obtain ⟨hwf', -, hN, -⟩ := Store.internC2_spec_WF2 (v := bytesNode x) hwf (ConLecheX86.Link.kidsOK_bytes st x) hi
  obtain ⟨ent, he, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hN
  have h1 : h' < st'.top := hwf'.toWF.lt_top he
  have h2 : st'.top ≤ st'.cap := hwf'.top_le
  have h3 : st'.cap ≤ 2 ^ 32 := hwf'.cap_le
  lia

theorem sub8_eq (lo b : BitVec 64) (hlo : lo.toNat + 8 ≤ b.toNat) :
    lo + BitVec.ofNat 64 (b.toNat - 8 - lo.toNat) = b - 8#64 := by
  have := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem add8_eq (b : BitVec 64) : b - 8#64 + BitVec.ofNat 64 8 = b := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem area_split (lo b : BitVec 64) (N len rnd : Nat) (hlo : lo.toNat + 8 ≤ b.toNat)
    (hN : N = b.toNat + rnd - lo.toNat) (hl : len ≤ rnd) (hr : b.toNat + rnd ≤ 2 ^ 64) :
    memRegion lo N ⊢ ∃∗ old : List (BitVec 8), ⌜old.length = len⌝ ∗ ((b ↦ₛ old) ∗
      (memRegion lo (b.toNat - 8 - lo.toNat) ∗
        (memRegion (b - 8#64) 8 ∗ memRegion (b + BitVec.ofNat 64 len) (rnd - len)))) := by
  have e : N = (b.toNat - 8 - lo.toNat) + (8 + (len + (rnd - len))) := by lia
  rw [e, memRegion_split lo _ _ (by lia), sub8_eq lo b hlo, memRegion_split _ 8 _ (by lia), add8_eq,
    memRegion_split b len _ (by lia), memRegion_eq_bytes (a := b) (n := len) (by lia)]
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists]
  refine sepExists_elim fun old => Entails.trans ?_ (Entails.sepExists_intro old)
  exact Entails.of_eq (by ac_rfl)

/-- **The frame of the copy, carved from the stack area of the arm's memory**: the buffer (any bytes) first, the
arena second (the copy reads it), the rest after. -/
theorem sat_split {m : Mem 64} {RA RB AR T1 T2 H1 H2 H3 Vc SB LC LM R : SepProp} {lo b : BitVec 64}
    {N len rnd : Nat} (hlo : lo.toNat + 8 ≤ b.toNat) (hN : N = b.toNat + rnd - lo.toNat) (hl : len ≤ rnd)
    (hr : b.toNat + rnd ≤ 2 ^ 64)
    (hm : m ⊨ RA ∗ RB ∗ ((AR ∗ T1 ∗ T2 ∗ H1 ∗ H2 ∗ H3) ∗ Vc ∗ SB ∗ LC ∗ LM ∗ memRegion lo N) ∗ R) :
    ∃ old : List (BitVec 8), old.length = len ∧
      m ⊨ (b ↦ₛ old) ∗ (AR ∗ ((T1 ∗ T2 ∗ H1 ∗ H2 ∗ H3) ∗ Vc ∗ (memRegion (b - 8#64) 8 ∗
        (RA ∗ RB ∗ SB ∗ LC ∗ LM ∗ memRegion lo (b.toNat - 8 - lo.toNat) ∗
          memRegion (b + BitVec.ofNat 64 len) (rnd - len) ∗ R)))) := by
  have h1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (area_split lo b N len rnd hlo hN hl hr))))))))) hm
  refine sat_expure (Satisfies.mono ?_ h1)
  refine Entails.trans (Entails.of_eq (show _ = (∃∗ old : List (BitVec 8), ⌜old.length = len⌝ ∗ ((b ↦ₛ old) ∗
      (memRegion lo (b.toNat - 8 - lo.toNat) ∗
        (memRegion (b - 8#64) 8 ∗ memRegion (b + BitVec.ofNat 64 len) (rnd - len))))) ∗
      (RA ∗ RB ∗ ((AR ∗ T1 ∗ T2 ∗ H1 ∗ H2 ∗ H3) ∗ Vc ∗ SB ∗ LC ∗ LM) ∗ R) by ac_rfl)) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun old => Entails.trans ?_ (Entails.sepExists_intro old)
  rw [sepConj_assoc]
  exact sepConj_mono_right (Entails.of_eq (by ac_rfl))

/-- The bytes lent back into the stack area: the area of the arm's cells from the buffer, the slot below it and
the pad above it. -/
theorem area_merge (lo b : BitVec 64) (N len rnd : Nat) (hlo : lo.toNat + 8 ≤ b.toNat)
    (hN : N = b.toNat + rnd - lo.toNat) (hl : len ≤ rnd) (hr : b.toNat + rnd ≤ 2 ^ 64)
    (bs : List (BitVec 8)) (hbs : bs.length = len) :
    (b ↦ₛ bs) ∗ (memRegion lo (b.toNat - 8 - lo.toNat) ∗
        (memRegion (b - 8#64) 8 ∗ memRegion (b + BitVec.ofNat 64 len) (rnd - len))) ⊢ memRegion lo N := by
  have e : N = (b.toNat - 8 - lo.toNat) + (8 + (len + (rnd - len))) := by lia
  rw [e, memRegion_split lo _ _ (by lia), sub8_eq lo b hlo, memRegion_split _ 8 _ (by lia), add8_eq,
    memRegion_split b len _ (by lia)]
  refine Entails.trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (hbs ▸ pointsToBytes_memRegion b bs))))

/-- **The cells with the joined arena in `StoreCells2`' place**: `GoArgs.cells` with the makers' units and the
scratch tier's units as one list, every other cell where `StoreCells2` and the old order had it. -/
theorem cells_join_old {V : Tables2} (x : GoArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) (h : img.us.length = x.img.limit) :
    x.cells B S img vi r = (((X86WP.Heap.pointsToWords32 B (img.us ++ x.sus)) ∗
      ConLecheX86.F2.Prove.Cap16.GoEntry.StoreRest S img) ∗ V.cells S vi ∗
      ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗ LitCell S x.lr ∗
      ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat)) := by
  rw [ConLecheX86.F2.Prove.Cap16.GoEntry.cells_join x B S img vi r h]
  exact (X86WP.Heap.SepProp.sepConj_assoc _ _ _).symm

/-- The cells at `out` from the bytes given back, the scratch cells last (the taken form). -/
theorem cells_last2 {A B S Vc SB LC LM R X Y SC : SepProp} (hXY : X ⊢ Y) :
    A ∗ B ∗ ((S ∗ Vc ∗ SB ∗ LC ∗ LM ∗ X ∗ SC) ∗ R) ⊢ A ∗ B ∗ ((S ∗ Vc ∗ SB ∗ LC ∗ LM ∗ Y ∗ SC) ∗ R) :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hXY))))))))

theorem rd_swap {Bf A G : SepProp} : Bf ∗ (A ∗ G) ⊢ A ∗ (Bf ∗ G) := Entails.of_eq (sepConj_left_comm _ _ _)

/-- A byte load at byte `n` of a list of 32-bit units (byte `n % 4` of unit `n / 4`). -/
theorem rd_byteU {P F : SepProp} {B : BitVec 64} {us : List (BitVec 32)} (n : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F) (hn : n / 4 < us.length) {ea : BitVec 64}
    (hea : ea = B + BitVec.ofNat 64 n) :
    MemRd (Satisfies P) ea .W8 ((us.getD (n / 4) 0#32 >>> (8 * (n % 4))).setWidth 8) := by
  have := MemRd.of_words32_unitU (j := n / 4) (o := n % 4) (w := .W8) h (by simp [Width.bytes]; lia) hn
  have e : B + BitVec.ofNat 64 (4 * (n / 4)) + BitVec.ofNat 64 (n % 4) = B + BitVec.ofNat 64 n := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; lia
  rw [e] at this
  rw [hea]; exact this

/-- The registers of a state that kept all but `rax`, `rsi`, `rdi`, `r10` of `a`. -/
theorem regs_kept {a b : Reg64s} (h1 : b.rbx = a.rbx) (h2 : b.rcx = a.rcx) (h3 : b.rdx = a.rdx)
    (h4 : b.rbp = a.rbp) (h5 : b.rsp = a.rsp) (h6 : b.r8 = a.r8) (h7 : b.r9 = a.r9) (h8 : b.r11 = a.r11)
    (h9 : b.r12 = a.r12) (h10 : b.r13 = a.r13) (h11 : b.r14 = a.r14) (h12 : b.r15 = a.r15) :
    b = { a with rax := b.rax, rsi := b.rsi, rdi := b.rdi, r10 := b.r10 } := by
  cases a; cases b; simp only at *; subst_vars; rfl

variable [XHost] in
theorem wpS_regs {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {r : Reg64s} (h : s.regs = r) (hw : wpS p Q E { s with regs := r } M) :
    wpS p Q E s M := by
  subst h; exact hw

/-! ## The last clauses of `GoDone` across the pad-first string step -/

theorem nodeS_cases {st1 st2 : Store} {y : ByteArray} {h' : Handle} (hi : st1.internBC2 y = some (h', st2))
    (g : Handle) : st2.node? g = st1.node? g ∨ st2.node? g = some (bytesNode y) := by
  rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · rw [ConLecheX86.Link.addNode2_node?]
    by_cases hg : placeU st1.top (bytesNode y) = g
    · exact Or.inr (if_pos hg)
    · exact Or.inl (if_neg hg)

/-- A node of a `WF2` store lies below its top. -/
theorem lt_top_of_node {st : Store} (hwf : st.WF2) {h : Handle} {w : Node} (hn : st.node? h = some w) :
    h < st.top := by
  obtain ⟨ent, he, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
  exact hwf.toWF.lt_top he

theorem done4S {V : Tables2} {x : GoArgs V} {st1 st2 : Store} {img1 img2 : StoreImg2} {y : ByteArray} {h' : Handle}
    (hi : st1.internBC2 y = some (h', st2)) (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2)
    (hsok1 : ScratchOK x.src img1.us x.old) (hsag1 : SrcAgree x.src st1 x.sb) (hlim1 : img1.limit ≤ x.sb)
    (hdecl1 : st1.decl = x.st.decl)
    (hnw1 : ∀ (h : Handle) (v : NodeN), st1.node? h = some (.n v) → x.st.node? h = none →
      ConLecheX86.F2.Prove.Env.nw img1.us h = 0)
    (hcz1 : CacheZero2 st1 img1.us x.st.top)
    (hpz1 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us)
    (hpk : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us)
    {sus1 : List (BitVec 32)} {h0 : Nat} (hma1 : Moved.Marks x.src st1 x.img.limit x.sb x.old sus1) (hke1 : Moved.KeepFrom x.img.limit h0 x.sus sus1) :
    ScratchOK x.src img2.us x.old ∧ SrcAgree x.src st2 x.sb ∧ st2.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st2.node? h = some (.n v) → x.st.node? h = none →
        ConLecheX86.F2.Prove.Env.nw img2.us h = 0) ∧
      CacheZero2 st2 img2.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 st2 img2.us ∧
      Moved.Marks x.src st2 x.img.limit x.sb x.old sus1 ∧ Moved.KeepFrom x.img.limit (h0 + 2) x.sus sus1 := by
  have hX : Ext st1 st2 := (Store.internC2_spec_WF2 (v := bytesNode y) hwf1 (ConLecheX86.Link.kidsOK_bytes st1 y) hi).2.1
  have hcz' := ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_old hwf1.toWF hok1 hgr hcz1
  refine ⟨ConLecheX86.F2.Prove.Cap16.Scratch.scratch_carry hsok1 hok1 hsag1 hlim1 hgr,
    ConLecheX86.Prove.Cap16.Scratch.srcAgree_ext hsag1 hX,
    (ConLecheX86.F2.Prove.Cap16.GoLeafArms.decl_internC2 hi).trans hdecl1, ?_, ?_, hpk hpz1, Moved.Marks.internC2 (v := bytesNode y) hwf1.toWF hi hma1, hke1.mono (Nat.le_add_right _ _)⟩
  · intro h v hn2 hn0
    rcases nodeS_cases hi h with he | he
    · rw [he] at hn2
      rw [ConLecheX86.F2.Prove.Env.nw_grow hok1 hgr hn2]
      exact hnw1 h v hn2 hn0
    · rw [he] at hn2; rcases bytesNode_form (Option.some.inj hn2) with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  · intro h hP _
    rcases nodeS_cases hi h with he | he
    · rw [he]
      by_cases hlt : h < st1.top
      · exact hcz' h hP hlt
      · refine ⟨fun hk => ?_, fun hk => ?_⟩
        · exfalso; apply hlt
          rcases hk with ⟨_, hn, _⟩ | ⟨_, hn⟩ | ⟨_, hn⟩ <;> exact lt_top_of_node hwf1 hn
        · exfalso; apply hlt
          obtain ⟨_, _, hn⟩ := hk
          exact lt_top_of_node hwf1 hn
    · rw [he]
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rcases hk with ⟨_, hn, _⟩ | ⟨_, hn⟩ | ⟨_, hn⟩ <;>
          rcases bytesNode_form (Option.some.inj hn) with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      · obtain ⟨_, _, hn⟩ := hk
        rcases bytesNode_form (Option.some.inj hn) with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

variable [XHost]

/-! ## The two blocks the arm runs as pieces, placed by the placement of `go` -/

theorem copy_at {k : Nat} (hk : XInfixAt code k) :
    ∃ kc, XInfixAt ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_go__tstr_copy kc := by
  unfold code at hk
  exact ⟨_, infix_append_right (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left hk)))))))⟩

theorem mk_at {k : Nat} (hk : XInfixAt code k) :
    ∃ km, XInfixAt ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_go__tstr_mk km := by
  unfold code at hk
  exact ⟨_, infix_append_right (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left hk))))))⟩

/-! ## `st_intern_str` on bytes the caller owns: the lending -/

omit [XHost] in
/-- Owned bytes lend themselves read-only. -/
theorem lends_bytes (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ₛ bs) (a ↦ᵣ bs) :=
  fun _ hh => Lends.pointsToBytes a bs (pointsToBytes_length hh) _ hh

omit [XHost] in
theorem words32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
/-- The arena's 32-bit units (the engine's `↦₃₂*`) hold no read-only cell. -/
theorem units32_noRO (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
/-- The store's cells (second form) hold no read-only cell. -/
theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  simp only [StoreCells2, HotCellsApp2, HotCells]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    exact words32_noRO _ _ | exact units32_noRO _ _ | exact SepProp.NoRO.pointsTo32 _ _ |
    apply SepProp.NoRO.sepConj)

/-- What `st_intern_str`'s post leaves the caller who lent it the bytes. -/
def ISKeep (V : Tables2) (y : ByteArray) (x : MkArgs2 V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜x.st.internBC2 y = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      (∀ w ∈ ([] : List Nat), Fresh02 x.img img' s.regs.rax.toBitVec.toNat w) ∧
      (Store.PadsOK2 x.st x.img.us → Store.PadsOK2 st' img'.us)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi')

/-- **`st_intern_str` with the bytes lent**: the caller passes `rdi ↦ₛ bytes` with the store's and the other
tables' cells, and has the bytes back at the return, beside what `ISKeep` says. -/
def lendIS (V : Tables2) (y : ByteArray) : Contract (MkArgs2 V) :=
  X86WP.Heap.lendC (ConLecheX86.F2.Prove.Store.internBytesVC V y)
    (fun _ t => t.regs.rdi.toBitVec ↦ₛ (y.data.toList.map UInt8.toBitVec))
    (fun x t => StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi)
    (ISKeep V y)

theorem lendIS_meets (V : Tables2) (y : ByteArray) {e : Int64}
    (h : (ConLecheX86.F2.Prove.Store.internBytesVC V y).Meets 0 e) : (lendIS V y).Meets 0 e :=
  X86WP.Heap.meets_lend h _ (fun _ t => t.regs.rdi.toBitVec ↦ᵣ (y.data.toList.map UInt8.toBitVec)) _ _
    (fun _ _ => lends_bytes _ _)
    (fun _ _ => by
      show _ ⊢ (ConLecheX86.F2.Prove.Store.internBytesVC V y).pre _ _
      simp only [ConLecheX86.F2.Prove.Store.internBytesVC, mkVC2]
      exact Entails.of_eq (by ac_rfl))
    (fun x t s => by
      show (ConLecheX86.F2.Prove.Store.internBytesVC V y).post _ _ _ ⊢ _
      simp only [ConLecheX86.F2.Prove.Store.internBytesVC, mkVC2, ISKeep]
      exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
        Entails.trans (Entails.of_eq (by ac_rfl))
          (Lend.post_keep_left _ (t.regs.rdi.toBitVec ↦ᵣ (y.data.toList.map UInt8.toBitVec))))
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
        (SepProp.NoRO.sepConj (storeCells_noRO _ _ _) (V.noro _ _)))

/-! ## The region -/

omit [XHost] in
theorem keptCopy_refl (t : MachineData) : TstrCopy.KeptCopy t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A give-up of `go`: a give-up target with the entry's facts, and the caller's frame. -/
theorem go_end {V : Tables2} {n : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (goBelow V n).Outcome 0 x R ra t ⟨st, a⟩ := Or.inr ⟨h, hm⟩

theorem wpS_open3o {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B O F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ C a b c) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c)) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3o hm; h a b c hφ m hm'

set_option maxHeartbeats 4000000 in
theorem r_tstr {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V)
    (hint : ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC V y).Meets 0
      (Kraken.Labels.label! "st_intern_str"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 28) := by
  obtain ⟨kc, hkc⟩ := copy_at hk
  obtain ⟨km, hkm⟩ := mk_at hk
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hra, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 28 ∧
      Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, hdi32, hsbdi, hditop, hsome, hfit, hpz, hma0⟩, hdin⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsca⟩ := id hacc
  have hwfS : x.src.WF2 := hsok.1
  have hll : x.img.us.length = x.img.limit := ConLecheX86.F2.Prove.Cap16.GoEntry.len_limit hok
  obtain ⟨str, rfl⟩ := str_of_tag hwfS.toWF hnd htag
  obtain ⟨hw1, hwlen, hws32, hh1, hhtop, hws⟩ := str_words hwfS hsok.2.1 hnd
  have hsz : str.data.toList.length = str.size := Array.length_toList
  have hJ := hwh.join hll (Nat.le_trans hlimsb hsbdi)
  rw [units_bytes, ← hsz] at hJ
  rw [show (x.img.us ++ x.old).length = (x.img.us ++ x.sus).length by rw [List.length_append, List.length_append, hma0.len]] at hwlen hws32
  replace hw1 : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 str.data.toList.length := by
    unfold u64At at hw1 ⊢
    rw [hJ _ (by lia) (by lia), hJ _ (by lia) (by lia)]
    exact hw1
  have hT := t.regs.rsp.toBitVec.isLt
  have hslk : x.lo.toNat + 331776 ≤ x.lim.toNat := by
    have := hfit.1; simp only [ConLecheX86.Prove.F7.cStackSlack] at this; lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  have hlen35 : str.data.toList.length < 2 ^ 35 := by lia
  have hrdx : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) =
      BitVec.ofNat 64 str.data.toList.length := by
    rw [hbxN]; exact hw1
  have hrnd := rnd_eq _ hlen35
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact ConLecheX86.F2.Prove.Cap16.GoEntry.joinAcc hok hsa hsca
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  simp only [BodyMem]
  rw [cells_join_old x _ _ _ _ _ hll]
  simp only [ConLecheX86.F2.Prove.Cap16.GoEntry.StoreRest, ConLecheX86.Prove.F7.LimitCell]
  rw [← h14, ← h15]
  xrunH hk
  ·
    exact exit_end fun m hm => go_end ⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩
      (any_absorb (any_absorb (any_frame hm)))
  ·
    exact exit_end fun m hm => go_end ⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩
      (any_absorb (any_absorb (any_frame hm)))
  ·
    have hu1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    have hu2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim)
        (u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 2) + 15#64 &&&
          18446744073709551600#64) = false := by assumption
    rw [hrdx, hrnd] at hu2
    rw [hrdx, hrnd]
    have g1 := ult_false hu1
    have g2 := ult_false hu2
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at g2
    have hbuf : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * ((str.data.toList.length + 15) / 16))).toNat =
        t.regs.rsp.toBitVec.toNat - 8 - 16 * ((str.data.toList.length + 15) / 16) := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hW : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * ((str.data.toList.length + 15) / 16)))
        str.data.toList.length := by
      refine WrOK.within hSA.2.2 ?_
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    refine exit_runs fun m hm => ?_
    obtain ⟨old, hold, hm1⟩ := sat_split
      (b := s.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * ((str.data.toList.length + 15) / 16)))
      (len := str.data.toList.length) (rnd := 16 * ((str.data.toList.length + 15) / 16))
      (by rw [hbuf]; lia) (by rw [hbuf]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      (by lia) (by rw [hbuf]; lia) hm
    refine runs_trans (TstrCopy.copy_runs hkc _ (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 16#64)
      (s.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * ((str.data.toList.length + 15) / 16)))
      (str.data.toList.map UInt8.toBitVec) old _ ?hn ?hrd ?hR ?hW ?hold (keptCopy_refl _) ?h10 rfl rfl hm1) ?cont
    case hn => rw [List.length_map]; lia
    case hrd =>
      intro T _ i hi
      rw [List.length_map] at hi
      have hj : (4 * t.regs.rdi.toBitVec.toNat + 16 + i) / 4 < (x.img.us ++ x.sus).length := by lia
      have e1 : (4 * t.regs.rdi.toBitVec.toNat + 16 + i) / 4 = t.regs.rdi.toBitVec.toNat + 4 + i / 4 := by lia
      have e2 : (4 * t.regs.rdi.toBitVec.toNat + 16 + i) % 4 = i % 4 := by lia
      rw [← str_byte hwfS hsok.2.1 hnd i hi, ← e1, ← e2,
        ← show (x.img.us ++ x.sus).getD ((4 * t.regs.rdi.toBitVec.toNat + 16 + i) / 4) 0#32 = (x.img.us ++ x.old).getD ((4 * t.regs.rdi.toBitVec.toNat + 16 + i) / 4) 0#32 from
          hJ _ (by lia) (by lia)]
      refine rd_byteU (4 * t.regs.rdi.toBitVec.toNat + 16 + i) rd_swap hj ?_
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    case hR =>
      rw [List.length_map]
      refine RdOK.within hB ?_
      rw [src_off]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    case hW => rw [List.length_map]; exact hW
    case hold => rw [List.length_map]; exact hold
    case h10 => rw [List.length_map]; try rfl
    case cont =>
      intro st hst
      obtain ⟨hpc, hK, hm2⟩ := hst
      rw [hpc]
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, -, kdf, kk⟩ := hK
      have hKt : Kept t st.data := ConLecheX86.Prove.Exit.kept_trans hkept kk
      refine region_enter (s := st.data) hkm (label_head hkm rfl) hm2 ?_
      refine wpS_regs (regs_kept k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12) ?_
      xrunH hkm
      xcallHe (lendIS_meets V str (hint str)) with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := Fr)
      case hd => lia
      case hmem =>
        rw [← ConLecheX86.F2.Prove.Cap16.GoEntry.arena_join hll]
        simp only [lendIS, X86WP.Heap.lendC, ConLecheX86.F2.Prove.Store.internBytesVC, mkVC2, StoreCells2,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      case hdf => exact kdf.trans hdf
      case hargs =>
        simp only [lendIS, X86WP.Heap.lendC, ConLecheX86.F2.Prove.Store.internBytesVC, mkVC2, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok, hvok, ?_⟩
        rw [List.length_map]; simp only [BitVec.toNat_ofNat]; lia
      case hacc =>
        simp only [lendIS, X86WP.Heap.lendC, ConLecheX86.F2.Prove.Store.internBytesVC, mkVC2, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨by rw [h14, h15]; exact hsa, by rw [h14]; exact hva, ?_⟩
        rw [List.length_map]; exact RdOK.of_wr hW
      case hstk =>
        simp only [StackAt, Reg64s.get64]
        refine ⟨RdOK.within_wr hSA.2.2 ?_, WrOK.within hSA.2.2 ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨ha, -, he14, he15, hedf, hek⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted,
          he14.trans (by xn h14), he15.trans (by xn h15), hedf,
          ConLecheX86.Prove.Exit.kept_trans hKt hek⟩ ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s' _
        simp only [lendIS, X86WP.Heap.lendC, ISKeep]
        refine wpS_open3o (fun st' img' vi' hφ => ?_)
        obtain ⟨hi, hok', hvok', hva', hgr', -, hpk'⟩ := hφ
        xrunH hkm
        xcut .ret
        · refine ⟨⟨by xnormt; rw [BitVec.add_comm, BitVec.sub_add_cancel]; exact hsp,
            by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15, rfl, hKt, hal,
            hargs, hacc, hra, hlim⟩, internB_lt32 hwf hi⟩
        · simp only [OutMem, GoDone]
          obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := done4S (x := x) hi hwf hok hgr' hsok hsag hlimsb rfl
            (fun _ _ h1 h0 => by rw [h1] at h0; cases h0)
            (ConLecheX86.F2.Prove.Cap16.GoLeafArms.cacheZero_refl x.st x.img.us) hpz hpk' hma0
            (Moved.KeepFrom.refl x.img.limit t.regs.rdi.toBitVec.toNat x.sus)
          refine sat_close4 st' img' vi' x.sus ⟨promoted_internB hwf hnd hi, hok', hvok',
            by rw [← h14]; exact hva', hgr', ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_internC2 hi hlr,
            d1, d2, d3, d4, d5, d6, d7, d8⟩ ?_
          simp only [GoArgs.cells, StoreCells2, ConLecheX86.Prove.F7.LimitCell]
          rw [← h14, ← h15]
          refine Satisfies.mono (cells_last2 (area_merge x.lo
            (s.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * ((str.data.toList.length + 15) / 16)))
            _ str.data.toList.length (16 * ((str.data.toList.length + 15) / 16))
            (by rw [hbuf]; lia) (by rw [hbuf]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
            (by lia) (by rw [hbuf]; lia) (str.data.toList.map UInt8.toBitVec) (by rw [List.length_map]))) ?_
          simp only [StoreCells2] at hm
          xnorm_at hm
          xsep hm
        · simp [GoCut.meas]

end ConLecheX86.F2.Prove.Cap16.GoTstr
