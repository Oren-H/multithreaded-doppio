import ConLecheX86.Prove.F11.Tbl.CheckTables151Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2

namespace ConLecheX86.Prove.F11.Tbl.CheckTablesTail81

open ConLecheX86.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151

theorem lo32_put81 (x : BitVec 64) (v : BitVec 32) : BitVec.setWidth 32 (putW x 0 .W32 v) = v := by
  have := lo_putW x v
  rwa [BitVec.ushiftRight_zero] at this

theorem flag0_81 (c : Bool) (h : BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 c.toNat)) ≠ 0#32) :
    c = true := by
  cases c
  · exact absurd (by decide) h
  · rfl

/-- The flag word after `andl %eax, 8(%rsp)` of `all_lparams_defined` (the form `xrun` writes): nonzero only if
the header bit was clear (`cb`) and the callee said yes. -/
theorem flag1_81 {cb v1 : Bool} {r : BitVec 64} (hr : r.toNat = v1.toNat) :
    BitVec.setWidth 32 (putW ((0#64).replaceLow (BitVec.ofNat 8 cb.toNat)) 0 Width.W32
      (BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 cb.toNat)) &&& BitVec.setWidth 32 r)) ≠ 0#32 →
    cb = true ∧ v1 = true := by
  intro h
  rw [lo32_put81] at h
  obtain ⟨h1, h2⟩ := and_ne h
  exact ⟨flag0_81 cb h1, resB_true hr (beq_eq_false_iff_ne.mpr h2)⟩

/-- The flag word after one more `andl %eax, 8(%rsp)`. -/
theorem flag2_81 {f r : BitVec 64} :
    BitVec.setWidth 32 (putW f 0 Width.W32 (BitVec.setWidth 32 f &&& BitVec.setWidth 32 r)) ≠ 0#32 →
    BitVec.setWidth 32 f ≠ 0#32 ∧ BitVec.setWidth 32 r ≠ 0#32 := by
  intro h
  rw [lo32_put81] at h
  exact and_ne h

/-- The state with the loop's registers written as the cut state's (for the stepping). -/
theorem u_eq81 {u s : MachineData} (h1 : u.regs.rsp = s.regs.rsp) (h2 : u.regs.rbx = s.regs.rbx)
    (h3 : u.regs.rbp = s.regs.rbp) (h4 : u.regs.r12 = s.regs.r12) (h5 : u.regs.r13 = s.regs.r13)
    (h6 : u.regs.r14 = s.regs.r14) (h7 : u.regs.r15 = s.regs.r15) (h8 : u.df = false) :
    u = { u with
      regs := ⟨u.regs.rax, s.regs.rbx, u.regs.rcx, u.regs.rdx, u.regs.rsi, u.regs.rdi, s.regs.rsp,
        s.regs.rbp, u.regs.r8, u.regs.r9, u.regs.r10, u.regs.r11, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15⟩
      df := false } := by
  rcases u with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  rfl

/-- An exit with a smaller memory assertion. -/
theorem exitS_ent81 {E : Int64 → MachineData → Prop} {l : Int64} {u : MachineData} {M M' : DataMem → Prop}
    (hM : ∀ m, M m → M' m) (h : ExitS E l u M') : ExitS E l u M :=
  fun m hm => h m (hM m hm)

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Tbl.CheckTablesTail81
