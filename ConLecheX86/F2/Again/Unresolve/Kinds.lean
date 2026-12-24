import ConLecheX86.F2.Again.Unresolve.Read

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Unresolve

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- An application, a lambda, an arrow. -/
theorem r_bin {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a f b : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.bin us bv a f b) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, v, hv, hfb⟩ := hpre
  have ha : a < us.length := by rw [hi.len]; have := hx.top; have := hx.fits; omega
  have hw : WrOK s.regs.r15.toBitVec (4 * us.length) := by rw [hi.len]; exact hacc.1
  obtain ⟨r1, r2, ⟨f1, f2, f3⟩, ⟨g1, g2, g3⟩⟩ := read_bin hx hi hlt hv hfb
  have hu3 : v.units = 3 := by rcases hfb with rfl | rfl | rfl <;> rfl
  have hsp3 := (hi.span hx hlt hv).1
  have hbyte := byte_two hx.wf hx.arena hx.marks hv hfb
  have hd2 : s.regs.rdi.toBitVec.toNat + 2 < us.length := by rw [hdi, hi.len]; have := hx.top; have := hx.fits; omega
  have x1 : (BitVec.setWidth 64 (us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f := by rw [hdi]; exact ix_of r1 f2
  have x2 : (BitVec.setWidth 64 (us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b := by rw [hdi]; exact ix_of r2 g2
  have y1 : (BitVec.setWidth 64 (us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < us.length := by rw [x1]; omega
  have y2 : (BitVec.setWidth 64 (us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < us.length := by rw [x2]; omega
  simp only [cells]
  xrun hk
  xcut (.two us bv a 3)
  · have hmid : Mid x a 3 us bv := by
      obtain ⟨n, rfl⟩ : ∃ n, v = .e n := by rcases hfb with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      have hno : ∀ j, ¬ FoldMay (.e n) a j := by
        rintro j (⟨h, -⟩ | ⟨⟨c, us, rfl⟩, -⟩)
        · rcases hfb with e | e | e <;> rw [e] at h <;> cases h
        · rcases hfb with e | e | e <;> cases e
      have := hi.mid hx hlt hv (us' := us) (bv' := bv) rfl (fun _ _ => rfl) (fun j h => absurd h (hno j)) (hi.tab_to hx hlt hv fun i h => by rcases hfb with e | e | e <;> rw [e] at h <;> cases h)
      rwa [hu3] at this
    refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hmid, (by first | trivial | rfl), 1, by decide, by first | trivial | rfl | decide, ?_⟩
    dsimp only
    rw [w32, w32, x1, x2, f3, g3]
    exact hbyte
  · simp only [cells]
    xsep hm
  · omega

set_option maxHeartbeats 4000000 in
/-- A let. -/
theorem r_let {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a ty w b : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.letk us bv a ty w b) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv⟩ := hpre
  have hzl := z45_len us a
  have hw : WrOK s.regs.r15.toBitVec (4 * (z45 us a).length) := by rw [hzl, hi.len]; exact hacc.1
  obtain ⟨⟨r1, f1, f2, f3⟩, ⟨r2, g1, g2, g3⟩, ⟨r3, h1, h2, h3⟩⟩ := read_let hx hi hlt hv
  have hu8 : (Node.e (.letE ty w b)).units = 8 := rfl
  have hsp3 := (hi.span hx hlt hv).1
  have hbyte := byte_let hx.wf hx.arena hx.marks hv
  have hd2 : s.regs.rdi.toBitVec.toNat + 6 < (z45 us a).length := by rw [hdi, hzl, hi.len]; have := hx.top; have := hx.fits; omega
  have x1 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = ty := by rw [hdi]; exact ix_of r1 f2
  have x2 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = w := by rw [hdi]; exact ix_of r2 g2
  have x3 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 6) 0#32)).toNat = b := by rw [hdi]; exact ix_of r3 h2
  have y1 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < (z45 us a).length := by rw [x1]; omega
  have y2 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < (z45 us a).length := by rw [x2]; omega
  have y3 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 6) 0#32)).toNat < (z45 us a).length := by rw [x3]; omega
  simp only [cells]
  xrun hk
  xcut (.two (z45 us a) bv a 8)
  · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), (by first | trivial | rfl), 2, by decide, by first | trivial | rfl | decide, ?_⟩
    dsimp only
    rw [w32, w32, (join_val _ _).1, (join_val _ _).2, x1, x2, x3, f3, g3, h3]
    exact hbyte
  · simp only [cells]
    xsep hm
  · omega

set_option maxHeartbeats 4000000 in
/-- A projection. -/
theorem r_proj {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a sn i e : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.proj us bv a sn i e) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv⟩ := hpre
  have hzl := z45_len us a
  have hw : WrOK s.regs.r15.toBitVec (4 * (z45 us a).length) := by rw [hzl, hi.len]; exact hacc.1
  obtain ⟨r1, f1, f2, f3⟩ := read_proj hx hi hlt hv
  have hu8 : (Node.e (.proj sn i e)).units = 8 := rfl
  have hsp3 := (hi.span hx hlt hv).1
  have hbyte := byte_proj hx.wf hx.arena hx.marks hv
  have hd2 : s.regs.rdi.toBitVec.toNat + 6 < (z45 us a).length := by rw [hdi, hzl, hi.len]; have := hx.top; have := hx.fits; omega
  have x1 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = e := by rw [hdi]; exact ix_of r1 f2
  have y1 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < (z45 us a).length := by rw [x1]; omega
  simp only [cells]
  xrun hk
  xcut (.two (z45 us a) bv a 8)
  · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), (by first | trivial | rfl), 1, by decide, by first | trivial | rfl | decide, ?_⟩
    dsimp only
    rw [w32, (res_val _).1, (res_val _).2, x1, f3, Nat.max_self, Nat.or_self]
    exact hbyte
  · simp only [cells]
    xsep hm
  · omega

set_option maxHeartbeats 4000000 in
/-- A constant: two more halves are made zero. -/
theorem r_const {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a c ls : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.const us bv a c ls) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, hsi, hax⟩ := hpre
  have hzl := z45_len us a
  have hw : WrOK s.regs.r15.toBitVec (4 * (z45 us a).length) := by rw [hzl, hi.len]; exact hacc.1
  obtain ⟨r1, f1, f2, f3⟩ := read_const hx hi hlt hv
  have hu8 : (Node.e (.const c ls)).units = 8 := rfl
  have hsp3 := (hi.span hx hlt hv).1
  have hbyte := byte_const hx.wf hx.arena hx.marks hv
  have hd2 : s.regs.rdi.toBitVec.toNat + 7 < (z45 us a).length := by rw [hdi, hzl, hi.len]; have := hx.top; have := hx.fits; omega
  have hz : ((z45 us a).set (s.regs.rdi.toBitVec.toNat + 6) 0#32).set (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32 = z2 (z45 us a) (a + 6) := by rw [hdi]; rfl
  have x1 : (BitVec.setWidth 64 ((((z45 us a).set (s.regs.rdi.toBitVec.toNat + 6) 0#32).set (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = ls := by
    rw [hz, hdi]; exact ix_of r1 f2
  have y1 : (BitVec.setWidth 64 ((((z45 us a).set (s.regs.rdi.toBitVec.toNat + 6) 0#32).set (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < (z45 us a).length := by
    rw [x1]; omega
  simp only [cells]
  xrun hk
  xcut (.put (z2 (z45 us a) (a + 6)) bv a 8)
  · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z67_mid hx hi hlt hv, (by first | trivial | rfl), ?_⟩
    refine Eq.trans ?_ hbyte.symm
    rw [x1, hz, f3, hax]
    exact const_val _
  · rw [hz] at hm
    simp only [cells]
    xsep hm
  · omega

set_option maxHeartbeats 4000000 in
/-- A free variable. -/
theorem r_fvar {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a i ty : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.fvar us bv a i ty) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, hsi, hax⟩ := hpre
  have hzl := z45_len us a
  have hw : WrOK s.regs.r15.toBitVec (4 * (z45 us a).length) := by rw [hzl, hi.len]; exact hacc.1
  obtain ⟨r0, i32, r1, f1, f2, f3⟩ := read_fvar hx hi hlt hv
  have hu6 : (Node.e (.fvar i ty)).units = 6 := rfl
  have hsp3 := (hi.span hx hlt hv).1
  have hbyte := byte_fvar hx.wf hx.arena hx.marks hv
  have hd2 : s.regs.rdi.toBitVec.toNat + 5 < (z45 us a).length := by rw [hdi, hzl, hi.len]; have := hx.top; have := hx.fits; omega
  have x0 : (z45 us a).getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 i := by rw [hdi]; exact r0
  have x1 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = ty := by rw [hdi]; exact ix_of r1 f2
  have y1 : (BitVec.setWidth 64 ((z45 us a).getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < (z45 us a).length := by rw [x1]; omega
  have i32n : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt i32
  simp only [cells]
  xrun hk
  ·
    rename_i h
    have h9 : ¬ 8 ≤ i := by
      rw [x0, BitVec.ult_eq_decide, decide_eq_true_iff, i32n, show (8#32).toNat = 8 from rfl] at h
      exact Nat.not_le.mpr h
    xcut (.put (z45 us a) bv a 6)
    · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), hsi, ?_⟩
      refine Eq.trans ?_ hbyte.symm
      rw [x1, f3, hax, ite_eq_right h9]
      exact fvar_val _
    · simp only [cells]
      xsep hm
    · omega
  ·
    rename_i h _
    have h9 : 8 ≤ i := by
      rw [x0, BitVec.ult_eq_decide, decide_eq_false_iff_not, i32n, show (8#32).toNat = 8 from rfl] at h
      exact Nat.not_lt.mp h
    xcut (.put (z45 us a) bv a 6)
    · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), hsi, ?_⟩
      refine Eq.trans ?_ hbyte.symm
      rw [x1, f3, hax, ite_eq_left h9]
      exact fvar_val8 _
    · simp only [cells]
      xsep hm
    · omega

set_option maxHeartbeats 4000000 in
/-- A bound variable: its handle goes into the table. -/
theorem r_bvar {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a i : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.bvar us bv a i) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, hsi, hax⟩ := hpre
  have hzl := z45_len us a
  have hw : WrOK s.regs.r15.toBitVec (4 * (z45 us a).length) := by rw [hzl, hi.len]; exact hacc.1
  obtain ⟨r1, i16⟩ := read_bvar hx hi hlt hv
  have hu6 : (Node.e (.bvar i)).units = 6 := rfl
  have hsp3 := (hi.span hx hlt hv).1
  have hbyte := byte_bvar hx.wf hx.arena hx.marks hv
  have hbl := hi.tab.len
  have ht : WrOK x.tb 262144 := hacc.2.1
  have hS : RdOK s.regs.r14.toBitVec 4096 := hacc.2.2
  have hd2 : s.regs.rdi.toBitVec.toNat + 5 < (z45 us a).length := by rw [hdi, hzl, hi.len]; have := hx.top; have := hx.fits; omega
  have hV : u64At (z45 us a) (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact r1
  have off : (x.tb + u64At (z45 us a) (s.regs.rdi.toBitVec.toNat + 2) * 4#64 - x.tb).toNat = 4 * i := by
    rw [hV, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64).toNat = 4 from rfl]
    omega
  have off2 : (u64At (z45 us a) (s.regs.rdi.toBitVec.toNat + 2) * 4#64).toNat = 4 * i := by
    rw [hV, BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64).toNat = 4 from rfl]
    omega
  have hVn : (u64At (z45 us a) (s.regs.rdi.toBitVec.toNat + 2)).toNat = i := by rw [hV, BitVec.toNat_ofNat]; omega
  have wT : WrOK (x.tb + u64At (z45 us a) (s.regs.rdi.toBitVec.toNat + 2) * 4#64) 4 := ht.within (by rw [off]; omega)
  have hT : 4 * i / 4 < bv.length := by omega
  have hset : bv.set (4 * i / 4) (BitVec.setWidth 32 s.regs.rdi.toBitVec) = bv.set i (BitVec.ofNat 32 a) := by
    rw [show 4 * i / 4 = i by omega]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat]
  simp only [cells]
  xrun hk
  ·
    rename_i h
    rw [hV, BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, show (65536#64).toNat = 65536 from rfl] at h
    omega
  ·
    xcut (.put (z45 us a) (bv.set i (BitVec.ofNat 32 a)) a 6)
    · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_bvar hx hlt hv i16), hsi, ?_⟩
      refine Eq.trans ?_ hbyte.symm
      rw [hax]; rfl
    · rw [off2, hset] at hm
      simp only [cells]
      xsep hm
    · omega

end ConLecheX86.F2.Again.Unresolve
