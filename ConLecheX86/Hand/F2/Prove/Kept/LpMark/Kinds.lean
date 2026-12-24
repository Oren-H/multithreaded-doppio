import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Regs

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Lp (LpKind LpSpec PsOK names lpKind kidsW)
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells rd_live2 rd_lp2 rd_tag2)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

variable [XHost]

open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3 kid1_read kid2_read kid3_read compound_units)
open ConLecheX86.Prove.F9.Lp (K1 K2 kid1 kid2 kid3 isLet)

/-- **`t`**: the label of the node's kind. -/
theorem r_t {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) (v : Node) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.t g c v) := by
  xenter hk
  obtain ⟨hC, hdi, hI, hv, hkd⟩ := hpre
  have hle : c ≤ x.h := (hI.wait c List.mem_cons_self).1
  obtain ⟨e14, e15, -, e3, hB, -, -⟩ := hC.facts
  obtain ⟨l1, l2, -⟩ := hC.live hI List.mem_cons_self
  obtain ⟨-, -, -, -, -, hwf, har, -⟩ := hC.st.args
  have htg := rd_tag2 har hv
  have hdi' := hdi
  rw [← hdi] at l1 htg
  simp only [Handle] at l1 htg hdi
  have htk : ∀ n, n < 256 → BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 n → tagOf v = n := fun n hn h => tag8_of htg hn (tag32_of hn h)
  have hM : ∀ s', Same s s' → Com ans x t s' { g with V := c :: g.V } (c :: g.V) := fun s' h => hC.met h
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  ·
    obtain ⟨a, b, rfl⟩ := shape6 (htk 6 (by decide) (by assumption))
    obtain ⟨hf, hlt⟩ := two_flds (a := a) (b := b) hC hle hv trivial rfl rfl
    xcut (.two { g with V := c :: g.V } c a b)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a, b]) rfl, hf, hlt⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 11 < turns g s + 17
      omega
  ·
    obtain ⟨a, b, rfl⟩ := shape7 (htk 7 (by decide) (by assumption))
    obtain ⟨hf, hlt⟩ := two_flds (a := a) (b := b) hC hle hv trivial rfl rfl
    xcut (.two { g with V := c :: g.V } c a b)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a, b]) rfl, hf, hlt⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 11 < turns g s + 17
      omega
  ·
    obtain ⟨n, us, rfl⟩ := ConLecheX86.Prove.F9.Lp.tag4 (htk 4 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid2_read hwf.toWF har hv trivial trivial
    xcut (.hi { g with V := c :: g.V } c us)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [us]) rfl, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 6 < turns g s + 17
      omega
  ·
    obtain ⟨us, rfl⟩ := ConLecheX86.Prove.F9.Lp.tag21 (htk 21 (by decide) (by assumption))
    xcut (.list g c us)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', hI, hv⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 7 < turns g s + 17
      omega
  ·
    obtain ⟨n, rfl⟩ := ConLecheX86.Prove.F9.Lp.tag20 (htk 20 (by decide) (by assumption))
    have hnm : (n : Nat) < c := ConLecheX86.Prove.F9.Lp.param_lt hwf.toWF hv
    have hf : u64At x.us (c + 2) = pack n 0 := ConLecheX86.F2.Prove.F9.Lp.rd_fields2 har hv
    xcut (.param g c n)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', hI, hv, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) (u64At_pack hf (by simp only [Handle] at *; omega) (by decide)).1 hnm⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 7 < turns g s + 17
      omega
  ·
    obtain ⟨a, b, rfl⟩ := shape18 (htk 18 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid1_read hwf.toWF har hv trivial trivial
    obtain ⟨u1, u2⟩ := kid2_read hwf.toWF har hv trivial trivial
    xcut (.max { g with V := c :: g.V } c a b)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a, b]) rfl, ⟨fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) u1 u2⟩, Nat.lt_of_lt_of_le u2 hle⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 11 < turns g s + 17
      omega
  · obtain ⟨a, b, rfl⟩ := shape19 (htk 19 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid1_read hwf.toWF har hv trivial trivial
    obtain ⟨u1, u2⟩ := kid2_read hwf.toWF har hv trivial trivial
    xcut (.max { g with V := c :: g.V } c a b)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a, b]) rfl, ⟨fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) u1 u2⟩, Nat.lt_of_lt_of_le u2 hle⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 11 < turns g s + 17
      omega
  ·
    obtain ⟨a, rfl⟩ := shape17 (htk 17 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid1_read hwf.toWF har hv trivial trivial
    xcut (.lo { g with V := c :: g.V } c a)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a]) rfl, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 6 < turns g s + 17
      omega
  ·
    obtain ⟨a, rfl⟩ := shape3 (htk 3 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid1_read hwf.toWF har hv trivial trivial
    xcut (.lo { g with V := c :: g.V } c a)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a]) rfl, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 6 < turns g s + 17
      omega
  ·
    obtain ⟨sn, i, e, rfl⟩ := ConLecheX86.Prove.F9.Lp.tag11 (htk 11 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid2_read hwf.toWF har hv trivial trivial
    xcut (.hi { g with V := c :: g.V } c e)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [e]) rfl, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 6 < turns g s + 17
      omega
  ·
    obtain ⟨a, b, d, rfl⟩ := ConLecheX86.Prove.F9.Lp.tag8 (htk 8 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid1_read hwf.toWF har hv trivial trivial
    obtain ⟨u1, u2⟩ := kid2_read hwf.toWF har hv trivial trivial
    obtain ⟨w1, w2⟩ := kid3_read hwf.toWF har hv rfl
    xcut (.let { g with V := c :: g.V } c a b d)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a, b, d]) rfl,
        ⟨fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) u1 u2, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) w1 w2⟩, Nat.lt_of_lt_of_le u2 hle, Nat.lt_of_lt_of_le w2 hle⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 16 < turns g s + 17
      omega
  ·
    xend
    refine m_end hC.rk.r14 hC.rk.r15 hC.rk.df (Satisfies.mono (wmem_any (x := x) (R := R) (ra := ra) (t := t) (g := g)) ?_)
    unfold WMem; rw [← e15]; exact hm
  ·
    obtain ⟨i, ty, rfl⟩ := ConLecheX86.Prove.F9.Lp.tag2 (htk 2 (by decide) (by assumption))
    obtain ⟨f1, f2⟩ := kid2_read hwf.toWF har hv trivial trivial
    xcut (.hi { g with V := c :: g.V } c ty)
    · exact ⟨hM _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [ty]) rfl, fld_units hC hv (units_lt rfl rfl (by simp [Node.words])) f1 f2⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 6 < turns g s + 17
      omega

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
