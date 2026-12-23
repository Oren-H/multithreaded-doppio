import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Frame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceByte
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7.ReduceNat (CPre name_facts ls_facts tag8_eq tag8_ne)
open ConLecheX86.Prove.F7.ReduceNat (FrameC t_of_s sub24_nat sub24_8 sub24_al const_kids tag_const_iff
  tag_natLit_iff slot_eq slot_ne)
open ConLecheX86.Prove.F7.RecEtaTele (to_any2)

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The answer of `whnf` for the index is neither a numeral nor the node of `Nat.zero`: no index. -/
theorem idx_none {fe : EnvV} {σ : RState} {z : Handle} (hz : ∃ us, σ.store.node? z =
      some (.e (.const (fe.wk.get .natZeroName) us)) ∧ σ.store.node? us = some (.ls []))
    (hwf : σ.store.WF) {w : Handle} {v : NodeE} (hv : σ.store.viewE? w = some v) (hnl : ∀ n, v ≠ .natLit n)
    (hne : w ≠ z) : rawNatIdxH? fe w σ = .ok (none, σ) := by
  obtain ⟨us0, hz, hl0⟩ := hz
  cases v with
  | const c u =>
    rw [idx_const hv]
    refine congrArg (fun o => Except.ok (o, σ)) (ite_eq_right ?_)
    rintro ⟨hu, hc⟩
    refine hne ?_
    have hcz : c = fe.wk.get .natZeroName := ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mp hc
    have hun : σ.store.node? u = some (.ls []) := ConLecheX86.Prove.F7.ReduceNat.node_of_viewLs hu
    have heu : u = us0 := ConLecheX86.Prove.F7.ReduceNat.node_inj hwf hun hl0
    subst heu
    subst hcz
    exact ConLecheX86.Prove.F7.ReduceNat.node_inj hwf (ConLecheX86.Prove.F5.Spine.node_of_viewE hv) hz
  | natLit n => exact absurd rfl (hnl n)
  | _ => exact idx_other hv hnl nofun

/-- The node of `Nat.zero` is the index 0. -/
theorem idx_zero {fe : EnvV} {σ : RState} {z : Handle} (hz : ∃ us, σ.store.node? z =
      some (.e (.const (fe.wk.get .natZeroName) us)) ∧ σ.store.node? us = some (.ls [])) :
    rawNatIdxH? fe z σ = .ok (some 0, σ) := by
  obtain ⟨us0, hz, hl0⟩ := hz
  rw [idx_const (ConLecheX86.Prove.F5.Spine.viewE_of_node hz)]
  exact congrArg (fun o => Except.ok (o, σ)) (ite_eq_left ⟨ConLecheX86.Prove.F7.ReduceNat.viewLs_of_node hl0,
    ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mpr rfl⟩)

set_option maxHeartbeats 2000000 in
/-- Behind the second `whnf`: the index of its answer. -/
theorem two_end {kk : Nat} (hk : XInfixAt code kk) (hview : LitView V)
    {Q : MachineData → Prop} {f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData} {σc : RState}
    {xc : KImg V} {φc : Nat} (hpre : CPre V f x t σc xc φc s) {tb w : Handle}
    (hbx : s.regs.rbx.toBitVec.toNat = tb) (hb : (σc.store.viewB? tb).isSome)
    (hax : s.regs.rax.toBitVec.toNat = w) (hl : (σc.store.viewE? w).isSome)
    (hrun : ∀ i, rawNatIdxH? x.fe w σc = .ok (i, σc) →
      rbM V K f x x.σ = (match i with | some n => getRest x.fe tb n | none => pure none : RM (Option H)) σc) :
    wpS (⸨prog|
        xorl %ebp, %ebp
        cmpb $9, 0(%r15,%rax,4)
        je reduce_byte__lit
        cmpl 8472(%r14), %eax
        jne reduce_byte__none
        jmp reduce_byte__get⸩) Q
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) 3)) s
      (SepProp.Satisfies (CMem V x R ra t xc φc)) := by
  have hBr := rdB hpre
  have hrep := krep hpre
  have hok := hrep.1
  have hL := hview _ _ _ hrep
  have hlen := hL.len
  have hslot : RdOK (s.regs.r14.toBitVec + 8472#64) 4 := rdSlot hpre 70 (by omega) (by decide)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have hw32 : w < 2 ^ 32 := (live_facts2 hok hv).2.2.2.2
  have hw3 : s.regs.rax.toBitVec.toNat + 3 ≤ xc.img.us.length := by rw [hax]; exact viewE_span hok hv
  simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← S_eq hpre, ← B_eq hpre]
  xrun hk
  · have h9 : (BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 9#8) = false := by assumption
    have h70 : (BitVec.setWidth 32 s.regs.rax.toBitVec == xc.hs.getD 70 0#32) = false := by assumption
    rw [hax] at h9
    have hnl : ∀ n, v ≠ .natLit n := fun u he => tag_ne hok hv h9 (by rw [he]; rfl)
    have hne : w ≠ (xc.hs.getD 70 0#32).toNat := slot_ne hax hw32 h70
    xcut (.none σc xc φc)
    · exact ⟨hpre, hrun none (idx_none hL.zero hok.wf hv hnl hne)⟩
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm
  · have h70 : BitVec.setWidth 32 s.regs.rax.toBitVec = xc.hs.getD 70 0#32 := by assumption
    have hw70 : w = (xc.hs.getD 70 0#32).toNat := slot_eq hax hw32 h70
    xcut (.get σc xc φc tb 0)
    · exact ⟨hpre, hbx, Or.inl rfl, hb, hrun (some 0) (by rw [hw70]; exact idx_zero hL.zero)⟩
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm
  · have h9 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 9#8 := by assumption
    have h11 : (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32 &&& 2048#32 == 0#32) = false := by assumption
    rw [hax] at h9 h11
    obtain ⟨n, rfl⟩ := natLit_of_tag (tag_eq hok hv h9)
    xcut (.get σc xc φc tb n)
    · exact ⟨hpre, hbx, Or.inr ⟨rfl, nat_big (V.payload hrep.2.1) hv h11⟩, hb, hrun (some n) (idx_lit hv)⟩
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm
  · have h9 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 9#8 := by assumption
    have h11 : xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32 &&& 2048#32 = 0#32 := by assumption
    rw [hax] at h9 h11
    obtain ⟨n, rfl⟩ := natLit_of_tag (tag_eq hok hv h9)
    obtain ⟨hn, hu⟩ := nat_small (V.payload hrep.2.1) hv h11
    have hu6 : (Node.e (.natLit n)).units = 6 := by simp [Node.units, Node.small, Node.words, hn]
    have hspan := (live_facts2 hok hv).2.2.2.1
    have hw6 : s.regs.rax.toBitVec.toNat + 6 ≤ xc.img.us.length := by rw [hax, ← hu6]; exact hspan
    clear hspan
    xrun hk
    xcut (.get σc xc φc tb n)
    · refine ⟨hpre, hbx, Or.inl ?_, hb, hrun (some n) (idx_lit hv)⟩
      show (u64At xc.img.us (s.regs.rax.toBitVec.toNat + 2)).toNat = n
      rw [hax, hu, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm

set_option maxHeartbeats 2000000 in
/-- Behind the first `whnf`: a byte array literal goes on to `whnf b`. -/
theorem two_mid {kk : Nat} (hk : XInfixAt code kk) (hview : LitView V)
    {Q : MachineData → Prop} {f : Nat} (hKB : KnotBelow V K (f + 1)) {x : KArgs V HD} {R : SepProp} {ra : Int64}
    {t s : MachineData} {σc : RState}
    {xc : KImg V} {φc : Nat} (hpre : CPre V f x t σc xc φc s) {a b w : Handle}
    (hbp : s.regs.rbp.toBitVec.toNat = b) (hlb : LiveE σc.store b)
    (hw : (K x.fe f x.e).whnf x.a.d a x.σ = .ok (w, σc)) (hax : s.regs.rax.toBitVec.toNat = w)
    (hl : (σc.store.viewE? w).isSome) (hrun : rbM V K f x x.σ = twoRest (K x.fe f x.e) x.fe x.a.d a b x.σ) :
    wpS (⸨prog|
        cmpb $10, 0(%r15,%rax,4)
        jne reduce_byte__none
        cmpl $0, 12(%r15,%rax,4)
        je reduce_byte__none
        movl 8(%r15,%rax,4), %ebx
        movl %ebp, %edi
        movq %r12, %rsi
        callq whnf
        xorl %ebp, %ebp
        cmpb $9, 0(%r15,%rax,4)
        je reduce_byte__lit
        cmpl 8472(%r14), %eax
        jne reduce_byte__none
        jmp reduce_byte__get⸩) Q
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) 3)) s
      (SepProp.Satisfies (CMem V x R ra t xc φc)) := by
  have hBr := rdB hpre
  have hrep := krep hpre
  have hok := hrep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have hw3 : s.regs.rax.toBitVec.toNat + 3 ≤ xc.img.us.length := by rw [hax]; exact viewE_span hok hv
  simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← S_eq hpre, ← B_eq hpre]
  xrun hk
  · have h10 : (BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 10#8) = false := by assumption
    rw [hax] at h10
    have hn : ∀ u, v ≠ .strLit u := fun u he => tag_ne hok hv h10 (by rw [he]; rfl)
    xcut (.none σc xc φc)
    · exact ⟨hpre, hrun.trans (two_none hw (raw_none hv hn))⟩
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm
  · have h10 : BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 10#8 := by assumption
    rw [hax] at h10
    obtain ⟨u, rfl⟩ := strLit_of_tag (tag_eq hok hv h10)
    have hu6 : (Node.e (.strLit u)).units = 6 := rfl
    have hspan := (live_facts2 hok hv).2.2.2.1
    have hw6 : s.regs.rax.toBitVec.toNat + 6 ≤ xc.img.us.length := by rw [hax, ← hu6]; exact hspan
    clear hspan
    obtain ⟨hsome, hkid⟩ := ByteLit.kid_bytes hok hv
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsome
    have hb32 : b < 2 ^ 32 := LiveE.lt32 hok.wf2 hlb
    xrun hk
    · have hz : xc.img.us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32 = 0#32 := by assumption
      rw [hax] at hz
      xcut (.none σc xc φc)
      · exact ⟨hpre, hrun.trans (two_none hw (raw_string hv (ByteLit.lt_of_hi hok hv hz)))⟩
      · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← S_eq hpre, ← B_eq hpre]
        xsep hm
    · have hz : (xc.img.us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32 == 0#32) = false := by assumption
      rw [hax] at hz
      have hu := ByteLit.ge_of_hi hok hv hz
      refine wpS_ent ?_ (call_go V K (by xtgt) (hKB f (Nat.lt_succ_self f)).whnf (nc := 0) (⟨b, x.a.d⟩ : HD) (by decide)
        (by exact hpre) (fuel_f hpre) ⟨ConLecheX86.Prove.F7.RecEtaTele.zext32 hbp hb32, depth hpre, hlb⟩ ?_)
      · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← S_eq hpre, ← B_eq hpre]
        xent
      · intro s2 w2 σ2 x2 φ2 hm2 hres2 hpre2 hbx2 _ hext2
        have hb2 := ByteLit.viewB_ext hext2 hbs
        refine two_end V K hk hview hpre2 (tb := litKid u) ?_ (by rw [hb2]; rfl) hres2.1 hres2.2 ?_
        · rw [hbx2]
          show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = litKid u
          rw [zext32, hax, ByteLit.word_lo hok hv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hkid
        · intro i hi
          have h := two_idx hw (raw_byte hv hu) hm2 hi
          cases i <;> exact hrun.trans h

set_option maxHeartbeats 2000000 in
/-- `ByteArray.getAsNat! a b` from the first call on. -/
theorem two_go {kk : Nat} (hk : XInfixAt code kk) (hview : LitView V)
    {Q : MachineData → Prop} {f : Nat} (hKB : KnotBelow V K (f + 1)) {x : KArgs V HD} {R : SepProp} {ra : Int64}
    {t s : MachineData} (hpre : CPre V f x t x.σ x.x x.φ s) {a b : Handle}
    (hdi : s.regs.rdi.toBitVec.toNat = a) (hsi : s.regs.rsi.toBitVec.toNat = x.a.d)
    (hbp : s.regs.rbp.toBitVec.toNat = b) (hla : LiveE x.σ.store a) (hlb : LiveE x.σ.store b)
    (hrun : rbM V K f x x.σ = twoRest (K x.fe f x.e) x.fe x.a.d a b x.σ) :
    wpS (⸨prog|
        callq whnf
        cmpb $10, 0(%r15,%rax,4)
        jne reduce_byte__none
        cmpl $0, 12(%r15,%rax,4)
        je reduce_byte__none
        movl 8(%r15,%rax,4), %ebx
        movl %ebp, %edi
        movq %r12, %rsi
        callq whnf
        xorl %ebp, %ebp
        cmpb $9, 0(%r15,%rax,4)
        je reduce_byte__lit
        cmpl 8472(%r14), %eax
        jne reduce_byte__none
        jmp reduce_byte__get⸩) Q
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) 3)) s
      (SepProp.Satisfies (CMem V x R ra t x.x x.φ)) := by
  refine call_go V K (by xtgt) (hKB f (Nat.lt_succ_self f)).whnf (nc := 0) (⟨a, x.a.d⟩ : HD) (by decide)
    hpre (fuel_f hpre) ⟨hdi, hsi, hla⟩ ?_
  intro s2 w σ2 x2 φ2 hm2 hres2 hpre2 _ hbp2 hext2
  exact two_mid V K hk hview hKB hpre2 (by rw [hbp2]; exact hbp) (LiveE.ext hext2 hlb) hm2 hres2.1 hres2.2 hrun

end Region
end
end ConLecheX86.F2.Prove.F7.ReduceByte
