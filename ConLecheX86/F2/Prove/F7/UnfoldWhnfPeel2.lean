import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.F2.Prove.F7.UnfoldWhnfM2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F7.WcR4Aux
import X86WP.Loop.Tactic

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

variable [XHost]

/-- The ghost of the loop: the model state, the store's image, the arena's base, the spine's arguments, the
lambda body the peel starts from, the state at the loop's entry, the rest of the memory. -/
structure PeelG where
  σ : RState
  img : StoreImg2
  B : BitVec 64
  args : List Handle
  b : Handle
  s0 : MachineData
  P : SepProp

/-- What holds at the peel's end and at its head (the handle `t` in `rdi`, the counter `i` in `rsi`, the spine's
length `k` in `r12`; `r9`, the buffer's address, as at the loop's entry). -/
def PeelInv (g : PeelG) (s : MachineData) : Prop :=
  s.regs.r15.toBitVec = g.B ∧ s.regs.r12.toBitVec.toNat = g.args.length ∧
    1 ≤ s.regs.rsi.toBitVec.toNat ∧ s.regs.rsi.toBitVec.toNat ≤ g.args.length ∧
    (g.σ.store.viewE? s.regs.rdi.toBitVec.toNat).isSome ∧
    betaPeelHF2 g.b 0 g.args.toArray 1 g.σ =
      betaPeelHF2 s.regs.rdi.toBitVec.toNat 0 g.args.toArray s.regs.rsi.toBitVec.toNat g.σ ∧
    StoreImgOK2 g.σ.store g.img ∧ X86WP.RdOK g.B (4 * g.img.us.length) ∧
    s.regs.rsp = g.s0.regs.rsp ∧ s.regs.r9 = g.s0.regs.r9 ∧ Kraken.X64.SysV.SavedRegs g.s0 s ∧ Kept g.s0 s ∧
    s.df = g.s0.df

/-- What holds at the loop head `unfold_whnf_c__peel` (the body): the invariant, `i < k`, and `t` a lambda. -/
def PeelHead (g : PeelG) (s : MachineData) : Prop :=
  PeelInv g s ∧ s.regs.rsi.toBitVec.toNat < g.args.length ∧
    ∃ ty bd, g.σ.store.viewE? s.regs.rdi.toBitVec.toNat = some (.lam ty bd)

/-- The loop's memory: the arena and the rest. -/
def PeelMem (g : PeelG) : SepProp := X86WP.Heap.pointsToWords32 g.B g.img.us ∗ g.P

/-- Where every run of the loop ends: at `unfold_whnf_c__peel_end`, the invariant, and the exit condition. -/
def PeelOut (g : PeelG) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "unfold_whnf_c__peel_end" ∧ PeelInv g st.data ∧
    (st.data.regs.rsi.toBitVec.toNat = g.args.length ∨
      ∃ tv, g.σ.store.viewE? st.data.regs.rdi.toBitVec.toNat = some tv ∧ ∀ ty b, tv ≠ .lam ty b) ∧
    SepProp.Satisfies (PeelMem g) st.data.dmem

inductive PCut | peel

/-- The one cut: the loop head, measure `k - i`. -/
def cutsP (g : PeelG) : Cuts PCut where
  lab | .peel => "unfold_whnf_c__peel"
  pre | .peel => fun s => PeelHead g s
  mem | .peel => fun _ => SepProp.Satisfies (PeelMem g)
  meas | .peel => fun s => g.args.length - s.regs.rsi.toBitVec.toNat

/-- The loop's text: its block `w4` and the block `w5` it falls into (the stepping stops at `w5`'s label). -/
def codePeel : Program :=
  ConLecheX86.F2.Prove.F7.UnfoldCode.w4 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f)

omit [XHost] in
/-- The tag byte of a word is `6` exactly when the node's tag is `6` (the header's low byte). -/
theorem tag6_iff {us : List (BitVec 32)} {j : Nat} {v : NodeE} (htag : fld (hdrAt us j) 0 8 = tagOf (Node.e v)) :
    BitVec.setWidth 8 (us.getD j 0#32) = 6#8 ↔ tagOf (Node.e v) = 6 := by
  have h := tag32u us j
  rw [htag, BitVec.toNat_setWidth] at h
  have hlt := (BitVec.setWidth 8 (us.getD j 0#32)).isLt
  constructor
  · intro h6
    rw [h6] at h
    rw [← h]; rfl
  · intro h6
    apply BitVec.eq_of_toNat_eq
    rw [h6] at h
    rw [BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 4000000 in
theorem r_peel {k : Nat} (hk : XInfixAt codePeel k) (g : PeelG) :
    (cutsP g).Region (PeelOut g) .peel := by
  xenter hk
  obtain ⟨⟨h15, h12, hi1, hik, hlive, hpeel, hok, hrd, hsp, hr9, hsaved, hkept, hdf⟩, hlt, ty, bd, htv⟩ := hpre
  have hrd' : X86WP.RdOK s.regs.r15.toBitVec (4 * g.img.us.length) := by rw [h15]; exact hrd
  obtain ⟨htag, hfld, h2t, hend, h32⟩ := live_facts2 hok htv
  have hdi : s.regs.rdi.toBitVec.toNat < g.img.us.length := by
    have := Node.units_pos (Node.e (NodeE.lam ty bd)); omega
  have hfb : g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 bd := hfld.2
  have hu3 : (Node.e (NodeE.lam ty bd)).units = 3 := rfl
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < g.img.us.length := by omega
  have h64 := s.regs.r12.toBitVec.isLt
  have hsi1 : (s.regs.rsi.toBitVec + 1#64).toNat = s.regs.rsi.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨-, hlb⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf htv
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hlb
  obtain ⟨htagb, -, -, hendb, hb32⟩ := live_facts2 hok hbv
  have hdi1 : (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = bd :=
    unit_val hfb hb32
  have hdb : (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      g.img.us.length := by
    have := Node.units_pos (Node.e bv); omega
  have htagb' : fld (hdrAt g.img.us
      (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat) 0 8 = tagOf (Node.e bv) := by
    rw [hdi1]; exact htagb
  have hpeel' : betaPeelHF2 g.b 0 g.args.toArray 1 g.σ = betaPeelHF2 (BitVec.setWidth 64
      (g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0 g.args.toArray
      (s.regs.rsi.toBitVec + 1#64).toNat g.σ := by
    rw [hdi1, hsi1, hpeel]
    exact uwp_step hlt htv
  have hlive' : (g.σ.store.viewE? (BitVec.setWidth 64
      (g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat).isSome := by
    rw [hdi1]; exact hlb
  simp only [PeelMem]
  rw [← h15]
  have hmB : ∀ m' : DataMem, SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.img.us ∗ g.P) m' →
      SepProp.Satisfies (PeelMem g) m' := fun m' h => by simp only [PeelMem]; rw [← h15]; exact h
  have hbv' : g.σ.store.viewE? (BitVec.setWidth 64
      (g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = some bv := by
    rw [hdi1]; exact hbv
  xrun hk stops ["unfold_whnf_c__peel_end"]
  ·
    rename_i hrc
    have hrcN := congrArg BitVec.toNat hrc
    refine exit_end (fun m' hm' => ⟨rfl, ⟨h15, h12, ?_, ?_, hlive', hpeel', hok, hrd, hsp, hr9, hsaved, hkept, hdf⟩,
      Or.inl ?_, hmB m' hm'⟩)
    · show 1 ≤ (s.regs.rsi.toBitVec + 1#64).toNat
      omega
    · show (s.regs.rsi.toBitVec + 1#64).toNat ≤ g.args.length
      omega
    · show (s.regs.rsi.toBitVec + 1#64).toNat = g.args.length
      omega
  ·
    rename_i hne h6
    have hne1 : s.regs.rsi.toBitVec + 1#64 ≠ s.regs.r12.toBitVec := by simpa using hne
    have hne2 : (s.regs.rsi.toBitVec + 1#64).toNat ≠ s.regs.r12.toBitVec.toNat :=
      fun h => hne1 (BitVec.eq_of_toNat_eq h)
    have hte : tagOf (Node.e bv) = 6 := (tag6_iff htagb').mp h6
    obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag hte
    refine exit_cut .peel rfl (fun m' hm' => ⟨⟨⟨h15, h12, ?_, ?_, hlive', hpeel', hok, hrd, hsp, hr9, hsaved, hkept, hdf⟩,
      ?_, ty', bd', hbv'⟩, hmB m' hm', ?_⟩)
    · show 1 ≤ (s.regs.rsi.toBitVec + 1#64).toNat
      omega
    · show (s.regs.rsi.toBitVec + 1#64).toNat ≤ g.args.length
      omega
    · show (s.regs.rsi.toBitVec + 1#64).toNat < g.args.length
      omega
    · show g.args.length - (s.regs.rsi.toBitVec + 1#64).toNat < g.args.length - s.regs.rsi.toBitVec.toNat
      omega
  ·
    rename_i hne hn6
    have hn6' : ¬ BitVec.setWidth 8 (g.img.us.getD (BitVec.setWidth 64
        (g.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 6#8 := by
      simpa using hn6
    refine exit_end (fun m' hm' => ⟨rfl, ⟨h15, h12, ?_, ?_, hlive', hpeel', hok, hrd, hsp, hr9, hsaved, hkept, hdf⟩,
      Or.inr ⟨bv, hbv', ?_⟩, hmB m' hm'⟩)
    · show 1 ≤ (s.regs.rsi.toBitVec + 1#64).toNat
      omega
    · show (s.regs.rsi.toBitVec + 1#64).toNat ≤ g.args.length
      omega
    · exact ConLecheX86.Prove.F7.WhnfCore.notlam_of_tag (fun h6 => hn6' ((tag6_iff htagb').mpr h6))

/-- **The peel loop at its block**: every run from the loop head reaches `unfold_whnf_c__peel_end` with
`PeelOut`. -/
theorem peel_runs_code {k : Nat} (hk : XInfixAt codePeel k) (g : PeelG)
    {s : MachineData} (hpre : PeelHead g s) (hmem : SepProp.Satisfies (PeelMem g) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__peel") s (PeelOut g) :=
  (cutsP g).runs_label (fun i => match i with | .peel => r_peel hk g) .peel rfl hpre hmem

theorem peel_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) :
    ∃ k', XInfixAt codePeel k' := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  have h2 := h1.append_left.append_left.append_left
  have e : ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1 ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3f) ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w4 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f) =
      (ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1 ++
        ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3f)) ++ codePeel := by
    simp only [codePeel, List.append_assoc]
  rw [e] at h2
  exact ⟨_, h2.append_right⟩

theorem peel_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) (g : PeelG)
    {s : MachineData} (hpre : PeelHead g s) (hmem : SepProp.Satisfies (PeelMem g) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__peel") s (PeelOut g) :=
  peel_runs_code (peel_infix hk).choose_spec g hpre hmem

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
