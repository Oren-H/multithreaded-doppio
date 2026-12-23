import ConLecheX86.F2.Prove.F7.V13.DefeqLazyCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.V13.DefeqLazy
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (st1 st2 st2b st3 tailL tailU tailP tailF LzM kc_split RM.match_some RM.match_none st2_first
  st2b_run tailL_verdict tailL_unknown headIsProj_run tailP_stuck tailP_full tailF_stuck tailF_restart rax_ob rax_ob2
  isProj_of_tag notProj_of_tag tag_of_eq tag_of_ne qd_apps WcSlot fuel_sub2 fuel_ge2 ls_word node_lt kind6_ne headZ_of headZ_of_zero ne_of_w32
  w32_eq_iff)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-- A block of a program between two others, placed. -/
theorem blk_at {c pre b post : Program} {k : Nat} (h : c = pre ++ b ++ post) (hk : XInfixAt c k) :
    XInfixAt b (k + pre.length) := by
  rw [h] at hk
  exact hk.append_left.append_right

/-- Where the walk `b_pz1_l` sits in the code. -/
theorem at_b_pz1_l {k : Nat} (hk : XInfixAt code k) :
    XInfixAt (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz1_l") (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0) (b := b_pz1_l)
    (post := b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t ++ b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the code behind the walk `b_pz1_l` sits. -/
theorem at_b_pz1_l_t {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b_pz1_l_t (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz1_l").length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l) (b := b_pz1_l_t)
    (post := b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t ++ b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc, List.append_nil]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

omit [XHost] in
/-- Where the code behind the walk `b_pz1_l` ends. -/
theorem end_b_pz1_l_t (k : Nat) :
    k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz1_l").length + b_pz1_l_t.length =
      k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length := rfl

/-- Where the walk `b_s_pz1_l` sits in the code. -/
theorem at_b_s_pz1_l {k : Nat} (hk : XInfixAt code k) :
    XInfixAt (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__s_pz1_l") (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0) (b := b_s_pz1_l)
    (post := b_s_pz1_l_t ++ b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the code behind the walk `b_s_pz1_l` sits. -/
theorem at_b_s_pz1_l_t {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b_s_pz1_l_t (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__s_pz1_l").length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l) (b := b_s_pz1_l_t)
    (post := b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc, List.append_nil]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

omit [XHost] in
/-- Where the code behind the walk `b_s_pz1_l` ends. -/
theorem end_b_s_pz1_l_t (k : Nat) :
    k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__s_pz1_l").length + b_s_pz1_l_t.length =
      k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length := rfl

/-- Where the walk `b_pz2i_l` sits in the code. -/
theorem at_b_pz2i_l {k : Nat} (hk : XInfixAt code k) :
    XInfixAt (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz2i_l") (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t) (b := b_pz2i_l)
    (post := b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the code behind the walk `b_pz2i_l` sits. -/
theorem at_b_pz2i_l_t {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b_pz2i_l_t (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz2i_l").length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t ++ b_pz2i_l) (b := b_pz2i_l_t)
    (post := b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc, List.append_nil]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

omit [XHost] in
/-- Where the code behind the walk `b_pz2i_l` ends. -/
theorem end_b_pz2i_l_t (k : Nat) :
    k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz2i_l").length + b_pz2i_l_t.length =
      k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length := rfl

/-- Where the walk `b_pz2_l` sits in the code. -/
theorem at_b_pz2_l {k : Nat} (hk : XInfixAt code k) :
    XInfixAt (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz2_l") (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t ++ b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2) (b := b_pz2_l)
    (post := b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the code behind the walk `b_pz2_l` sits. -/
theorem at_b_pz2_l_t {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b_pz2_l_t (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz2_l").length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t ++ b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l) (b := b_pz2_l_t)
    (post := b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l ++ b_s_pz2_l_t) (by simp only [code, List.append_assoc, List.append_nil]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

omit [XHost] in
/-- Where the code behind the walk `b_pz2_l` ends. -/
theorem end_b_pz2_l_t (k : Nat) :
    k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz2_l").length + b_pz2_l_t.length =
      k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length + b_pz2_l.length + b_pz2_l_t.length := rfl

/-- Where the walk `b_s_pz2_l` sits in the code. -/
theorem at_b_s_pz2_l {k : Nat} (hk : XInfixAt code k) :
    XInfixAt (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__s_pz2_l") (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length + b_pz2_l.length + b_pz2_l_t.length + b_s_pz1_c.length + b_s_pz2.length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t ++ b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2) (b := b_s_pz2_l)
    (post := b_s_pz2_l_t) (by simp only [code, List.append_assoc]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the code behind the walk `b_s_pz2_l` sits. -/
theorem at_b_s_pz2_l_t {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b_s_pz2_l_t (k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length + b_pz2_l.length + b_pz2_l_t.length + b_s_pz1_c.length + b_s_pz2.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__s_pz2_l").length) := by
  have h := blk_at (pre := b_entry ++ b_q1 ++ b_q1n ++ b_pis ++ b_pi0 ++ b_pz1_l ++ b_pz1_l_t ++ b_pz2_c ++ b_q2 ++ b_q2n ++ b_s_q1n ++ b_s_pis ++ b_s_pi0 ++ b_s_pz1_l ++ b_s_pz1_l_t ++ b_pz2i_l ++ b_pz2i_l_t ++ b_q2h ++ b_q2c ++ b_np ++ b_full ++ b_restart ++ b_stuck ++ b_true ++ b_ret ++ b_pz1_c ++ b_pz2 ++ b_pz2_l ++ b_pz2_l_t ++ b_s_pz1_c ++ b_s_pz2 ++ b_s_pz2_l) (b := b_s_pz2_l_t)
    (post := []) (by simp only [code, List.append_assoc, List.append_nil]) hk
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

omit [XHost] in
/-- Where the code behind the walk `b_s_pz2_l` ends. -/
theorem end_b_s_pz2_l_t (k : Nat) :
    k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length + b_pz2_l.length + b_pz2_l_t.length + b_s_pz1_c.length + b_s_pz2.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__s_pz2_l").length + b_s_pz2_l_t.length =
      k + b_entry.length + b_q1.length + b_q1n.length + b_pis.length + b_pi0.length + b_pz1_l.length + b_pz1_l_t.length + b_pz2_c.length + b_q2.length + b_q2n.length + b_s_q1n.length + b_s_pis.length + b_s_pi0.length + b_s_pz1_l.length + b_s_pz1_l_t.length + b_pz2i_l.length + b_pz2i_l_t.length + b_q2h.length + b_q2c.length + b_np.length + b_full.length + b_restart.length + b_stuck.length + b_true.length + b_ret.length + b_pz1_c.length + b_pz2.length + b_pz2_l.length + b_pz2_l_t.length + b_s_pz1_c.length + b_s_pz2.length + b_s_pz2_l.length + b_s_pz2_l_t.length := rfl

omit [XHost] in
/-- The tag 5 is an application node's. -/
theorem app_of_tag5 {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagOf] at h ⊢

set_option maxHeartbeats 1000000 in
/-- **The walk entered at its loop**: at the label `L` with `rdx` = an application node `x.e`; the walk's end goes on in the
block `bH` behind it from the state `walkOutD s s'` (every register but `rdx` and the flags those of `s`) with `rdx` = the
spine head, a live node; the arena words and the frame `F` as before. -/
theorem walk_at_to {L : String} {bH : Program} {kL e : Nat}
    (hbW : XInfixAt (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk L) kL)
    (hbH : XInfixAt bH (kL + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk L).length))
    (he : kL + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk L).length + bH.length = e)
    {T : MachineState → Prop} {s : MachineData} {P : SepProp} (x : ConLecheX86.F2.Prove.F5.Spine.SpArgs) (F : SepProp)
    (hdx : s.regs.rdx.toBitVec.toNat = x.e) (happ : ∃ f a, x.st.viewE? x.e = some (.app f a)) (hok : StoreImgOK2 x.st x.img)
    (hacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length))
    (hmem : P ⊢ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F)
    (hret : ∀ (s' : MachineData) (f0 a0 h : Nat), x.st.viewE? x.e = some (.app f0 a0) →
      Red.appFnS x.st x.e = some h → (x.st.viewE? h).isSome → s'.regs.rdx.toBitVec.toNat = h →
      wpS bH (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T)
        (ConLecheX86.Hand.Prove.F5.HeadWalk.walkOutD s s')
        (SepProp.Satisfies ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨f0, a0, hv⟩ := happ
  refine runs_trans (ConLecheX86.Hand.Prove.F5.HeadWalk.walk_runs hbW x F s
    (ConLecheX86.Hand.Prove.F5.HeadWalk.keptD_refl s m) (cur := x.e) hdx rfl ⟨f0, a0, hv⟩ (Nat.le_refl _) hok hacc
    (SepProp.Satisfies.mono hmem hm)) ?_
  rintro st ⟨hpc, hK, hm', h, hfn, hlh, hdxh⟩
  rw [hpc]
  exact ConLecheX86.Hand.Prove.F5.HeadWalk.walk_contD hbH he hK (hret st.data f0 a0 h hv hfn hlh hdxh) _ hm'

/-- An inner cut's facts hold at a state with the same registers but `rdx` and the flags. -/
theorem inPre_keptD {n : Nat} {x : KArgs V HHD} {t : MachineData} {σ : RState} {xi : KImg V} {φ : Nat} {dw : BitVec 64}
    {s s' : MachineData} (h : InPre V n x t σ xi φ dw s) (hK : ConLecheX86.Hand.Prove.F5.HeadWalk.KeptD s s') :
    InPre V n x t σ xi φ dw s' := by
  obtain ⟨-, -, -, hrbp, hsp, -, -, -, -, -, -, h12, h13, h14, h15, -, hdf, -⟩ := hK
  obtain ⟨a1, a2, -, rest⟩ := h
  unfold InPre
  rw [hsp, hdf, hrbp, h12, h13, h14, h15]
  exact ⟨a1, a2, Kept.intro, rest⟩

end ConLecheX86.F2.Prove.F7.V13.DefeqLazy
