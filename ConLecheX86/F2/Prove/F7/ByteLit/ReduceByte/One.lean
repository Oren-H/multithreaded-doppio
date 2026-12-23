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

set_option maxHeartbeats 2000000 in
/-- `ByteArray.size` of the bytes `tb`, behind `lit_ok(4)`: the flag's test, the number of the bytes, the maker. -/
theorem one_end {kk : Nat} (hk : XInfixAt code kk) {nc : Nat} (hnc : nc ≤ 65536)
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    {Q : MachineData → Prop} {f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData} {σc : RState}
    {xc : KImg V} {φc : Nat} (hpre : CPre V f x t σc xc φc s) {tb : Handle} {bs : ByteArray} {ok : Bool}
    (hbx : s.regs.rbx.toBitVec.toNat = tb) (hb : σc.store.viewB? tb = some bs)
    (hax : s.regs.rax.toBitVec.toNat = ok.toNat)
    (hno : ok = false → rbM V K f x x.σ = .ok (none, σc))
    (hyes : ok = true → ∀ r σ2, mkNatLitHF2 bs.size σc = .ok (r, σ2) → rbM V K f x x.σ = .ok (some r, σ2)) :
    wpS (⸨prog|
        testl %eax, %eax
        je reduce_byte__none
        movq 8(%r15,%rbx,4), %rdi
        callq st_mk_natlit
        jmp reduce_byte__ret⸩) Q
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) 2)) s
      (SepProp.Satisfies (CMem V x R ra t xc φc)) := by
  have hBr := rdB hpre
  have hrep := krep hpre
  obtain ⟨hlenw, hspan, hn32, -⟩ := ByteLit.bytes_at hrep.1 (V.payload hrep.2.1) hb
  have hsz : bs.data.toList.length = bs.size := Array.length_toList
  rw [hsz] at hlenw hn32
  have hbx4 : s.regs.rbx.toBitVec.toNat + 4 ≤ xc.img.us.length := by rw [hbx]; simp only [Handle] at *; omega
  clear hspan
  simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← S_eq hpre, ← B_eq hpre]
  xrun hk
  · rename_i hz
    have hok : ok = false := by
      cases ok with
      | false => rfl
      | true =>
        exfalso
        have h2 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, hax] at h2; exact absurd h2 (by decide)
    xcut (.none σc xc φc)
    · exact ⟨hpre, hno hok⟩
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm
  · rename_i hz
    have hok : ok = true := by
      cases ok with
      | true => rfl
      | false =>
        exfalso
        have e : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hax]; rfl
        rw [e] at hz; exact absurd hz (by decide)
    refine wpS_ent ?_ (mk_go V K hk hnc hmk (by exact hpre) bs.size ?_ (hyes hok))
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xent
    · show (u64At xc.img.us (s.regs.rbx.toBitVec.toNat + 2)).toNat = bs.size
      rw [hbx, hlenw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hn32 (by decide))

set_option maxHeartbeats 2000000 in
/-- `ByteArray.size b` behind `whnf b = w`: a byte array literal goes on to `lit_ok(4)`. -/
theorem one_mid {kk : Nat} (hk : XInfixAt code kk) {nc : Nat} (hnc : nc ≤ 65536)
    (hlit : (litByteK V nc).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    {Q : MachineData → Prop} {f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData} {σc : RState}
    {xc : KImg V} {φc : Nat} (hpre : CPre V f x t σc xc φc s) {b w : Handle}
    (hw : (K x.fe f x.e).whnf x.a.d b x.σ = .ok (w, σc)) (hax : s.regs.rax.toBitVec.toNat = w)
    (hl : (σc.store.viewE? w).isSome) (hrun : rbM V K f x x.σ = oneRest (K x.fe f x.e) x.fe x.a.d b x.σ) :
    wpS (⸨prog|
        cmpb $10, 0(%r15,%rax,4)
        jne reduce_byte__none
        cmpl $0, 12(%r15,%rax,4)
        je reduce_byte__none
        movl 8(%r15,%rax,4), %ebx
        movl $4, %edi
        callq lit_ok
        testl %eax, %eax
        je reduce_byte__none
        movq 8(%r15,%rbx,4), %rdi
        callq st_mk_natlit
        jmp reduce_byte__ret⸩) Q
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) 2)) s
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
    · exact ⟨hpre, hrun.trans (one_none hw (raw_none hv hn))⟩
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
    xrun hk
    · have hz : xc.img.us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32 = 0#32 := by assumption
      rw [hax] at hz
      xcut (.none σc xc φc)
      · exact ⟨hpre, hrun.trans (one_none hw (raw_string hv (ByteLit.lt_of_hi hok hv hz)))⟩
      · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← S_eq hpre, ← B_eq hpre]
        xsep hm
    · have hz : (xc.img.us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32 == 0#32) = false := by assumption
      rw [hax] at hz
      have hu := ByteLit.ge_of_hi hok hv hz
      have hgo := hrun.trans (one_some (fe := x.fe) hw (raw_byte hv hu))
      refine wpS_ent ?_ (call_go V K (by xtgt) hlit () hnc (by exact hpre) (fuel_top hpre) (by rfl) ?_)
      · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← S_eq hpre, ← B_eq hpre]
        xent
      · intro s2 lv σ2 x2 φ2 hm2 hres2 hpre2 hbx2 _ hext2
        have hb2 := ByteLit.viewB_ext hext2 hbs
        refine one_end V K hk hnc hmk hpre2 (tb := litKid u) ?_ hb2 hres2 ?_ ?_
        · rw [hbx2]
          show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = litKid u
          rw [zext32, hax, ByteLit.word_lo hok hv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hkid
        · intro h; subst h; exact hgo.trans (size_no hm2)
        · intro h r σ3 hm3; subst h; exact hgo.trans (size_ok hm2 hb2 hm3)

set_option maxHeartbeats 2000000 in
/-- **The label `reduce_byte__one`**: the head's name against `ByteArray.size`, then `whnf b`. -/
theorem r_one {kk : Nat} (hk : XInfixAt code kk) {nc : Nat} (hnc : nc ≤ 65536)
    (hlit : (litByteK V nc).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit")) (hview : LitView V) (f : Nat)
    (hKB : KnotBelow V K (f + 1)) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f1 b c us : Handle) :
    (cuts V K f x R ra t).Region ((reduceByteC V K f).Outcome 0 x R ra t) (.one f1 b c us) := by
  xenter hk
  obtain ⟨hpre, hax, hbp, he, h1, hl⟩ := hpre
  have hBr := rdB hpre
  have hrep := krep hpre
  have hok := hrep.1
  have hL := hview _ _ _ hrep
  have hlen := hL.len
  have hslot : RdOK (s.regs.r14.toBitVec + 8596#64) 4 := rdSlot hpre 101 (by omega) (by decide)
  obtain ⟨-, hub, -, hlb, -, hb32⟩ := app_units hok he
  obtain ⟨-, hfl, -, hspan, hf32⟩ := live_facts2 hok h1
  have hu8 : (Node.e (.const c us)).units = 8 := by first | rfl | simp [Node.units, Node.small, Node.words]
  rw [hu8] at hspan
  obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩⟩ := const_kids hok.wf h1
  have hc32 : c < 2 ^ 32 := (name_facts hok hcn).2.2
  have hus32 : us < 2 ^ 32 := (ls_facts hok hus).2.2.1
  have hu2 : x.x.img.us.getD (f1 + 2) 0#32 = BitVec.ofNat 32 c := (u64At_pack hfl hc32 hus32).1
  have hax8 : s.regs.rax.toBitVec.toNat + 8 ≤ x.x.img.us.length := by rw [hax]; exact hspan
  simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← S_eq hpre, ← B_eq hpre]
  xrun hk
  · have hne : (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32 == x.x.hs.getD 101 0#32) = false := by assumption
    rw [hax] at hne
    have hwk := wk_f hu2 hL.sizeN hne
    xcut (.none x.σ x.x x.φ)
    · refine ⟨hpre, ?_⟩
      rw [rbM, one_eq he h1 hl, hwk]; rfl
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xsep hm
  · have heq : x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32 = x.x.hs.getD 101 0#32 := by assumption
    rw [hax] at heq
    have hwk := wk_t hu2 hc32 hL.sizeN heq
    have hrun : rbM V K f x x.σ = oneRest (K x.fe f x.e) x.fe x.a.d b x.σ := by
      rw [rbM, one_eq he h1 hl, hwk]; rfl
    refine wpS_ent ?_ (call_go V K (by xtgt) (hKB f (Nat.lt_succ_self f)).whnf (nc := 0) (⟨b, x.a.d⟩ : HD) (by decide)
      (by exact hpre) (fuel_f hpre) ⟨ConLecheX86.Prove.F7.RecEtaTele.zext32 hbp hb32, depth hpre, hlb⟩ ?_)
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← S_eq hpre, ← B_eq hpre]
      xent
    · intro s2 w σ2 x2 φ2 hm2 hres2 hpre2 _ _ _
      exact one_mid V K hk hnc hlit hmk hpre2 hm2 hres2.1 hres2.2 hrun

end Region
end
end ConLecheX86.F2.Prove.F7.ReduceByte
