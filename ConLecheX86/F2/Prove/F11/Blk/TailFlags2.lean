import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.RbGShape2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo)

/-- Two constant offsets from one base, as one. -/
private theorem add_ofNat_add (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- One cell of 8 bytes taken off the bottom of a region (as `FieldSorts.split8`). -/
private theorem split8 {a a' : BitVec 64} {n m : Nat} (hm : m = 8 + n) (ha : a + 8#64 = a')
    (h : 8 + n ≤ 2 ^ 64) : memRegion a m = memRegion a 8 ∗ memRegion a' n := by
  subst hm; rw [memRegion_split a 8 n h, ← ha]

/-- **The frame given back**: the stack area up to the return cell is the area below `b` beside the nine
8-byte slots of the text's frame (`[b, b + 72)`). -/
private theorem frame_back {b lo : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 72 < 2 ^ 64) :
    memRegion lo ((b + 72#64).toNat - lo.toNat) =
      memRegion lo (b.toNat - lo.toNat) ∗ memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗
        memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗
        memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗
        memRegion (b + 64#64) 8 := by
  have hbt : (b + 72#64).toNat = b.toNat + 72 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion lo ((b + 72#64).toNat - lo.toNat) =
      memRegion lo (b.toNat - lo.toNat) ∗ memRegion b 72 := by
    rw [hbt, show b.toNat + 72 - lo.toNat = (b.toNat - lo.toNat) + 72 by omega,
      memRegion_split lo _ 72 (by omega)]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := lo.isLt
    omega
  rw [hsplit]
  congr 1
  rw [split8 (a := b) (a' := b + 8#64) (m := 72) (n := 64) rfl rfl (by decide),
    split8 (a := b + 8#64) (a' := b + 16#64) (m := 64) (n := 56) rfl (by bv_omega) (by decide),
    split8 (a := b + 16#64) (a' := b + 24#64) (m := 56) (n := 48) rfl (by bv_omega) (by decide),
    split8 (a := b + 24#64) (a' := b + 32#64) (m := 48) (n := 40) rfl (by bv_omega) (by decide),
    split8 (a := b + 32#64) (a' := b + 40#64) (m := 40) (n := 32) rfl (by bv_omega) (by decide),
    split8 (a := b + 40#64) (a' := b + 48#64) (m := 32) (n := 24) rfl (by bv_omega) (by decide),
    split8 (a := b + 48#64) (a' := b + 56#64) (m := 24) (n := 16) rfl (by bv_omega) (by decide),
    split8 (a := b + 56#64) (a' := b + 64#64) (m := 16) (n := 8) rfl (by bv_omega) (by decide)]

/-- **The two scratch arrays of the answer**, as the names array, its pad and the bytes `ib_ctor_groups` took. -/
private theorem nm_split (nm : BitVec 64) (nT nC : Nat) (h : round8 (4 * nT) + round8 (4 * nC) ≤ 2 ^ 64) :
    memRegion nm (round8 (4 * nT) + round8 (4 * nC)) =
      memRegion nm (4 * nT) ∗ memRegion (nm + BitVec.ofNat 64 (4 * nT)) (round8 (4 * nT) - 4 * nT) ∗
        memRegion (nm + BitVec.ofNat 64 (round8 (4 * nT))) (round8 (4 * nC)) := by
  have hr : 4 * nT ≤ round8 (4 * nT) := by unfold round8; omega
  rw [show round8 (4 * nT) + round8 (4 * nC)
      = 4 * nT + ((round8 (4 * nT) - 4 * nT) + round8 (4 * nC)) by omega,
    memRegion_split nm (4 * nT) _ (by omega),
    memRegion_split (nm + BitVec.ofNat 64 (4 * nT)) (round8 (4 * nT) - 4 * nT) (round8 (4 * nC))
      (by omega), add_ofNat_add nm (4 * nT) (round8 (4 * nT) - 4 * nT),
    show 4 * nT + (round8 (4 * nT) - 4 * nT) = round8 (4 * nT) by omega]

/-- A list of 32-bit cells is an owned region of its bytes (as `Leaf.ibList_region`). -/
private theorem ib_region (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList a vs ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil =>
    simp only [IbList, Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons v vs ih =>
    simp only [List.length_cons] at h
    simp only [IbList, Heap.pointsToWords32_cons, List.length_cons]
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega, memRegion_split a 4 _ (by omega)]
    refine sepConj_mono ?_ (ih (a + 4#64) (by omega))
    have := hpick_region_of_pts32 (Q := a ↦₃₂ v) (F := emp) (a := a) (v := v)
      (by rw [sepConj_emp]; exact entails_refl _)
    rwa [sepConj_emp] at this

/-- **The word `movl %eax, 24(%rbx)` leaves**: the low half is the bits, the high half (`SH_LVLS`) is kept,
which is what `hdrFin` says. -/
private theorem putW_halves (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 32) :
    putW x 0 Width.W32 (BitVec.ofNat 32 n) = halves n (BitVec.setWidth 32 (x >>> 32)).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW x 0 Width.W32 _ (by decide)]
  simp only [halves, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show Width.bytes Width.W32 = 4 from rfl,
    show Width.bits Width.W32 = 32 from rfl, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one,
    Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
  have hx := x.isLt
  omega

/-- `SH_BITS` is a three-bit field. -/
private theorem bitsOf_lt (large isProp pres : Bool) : bitsOf large isProp pres < 2 ^ 32 := by
  have h : bitsOf large isProp pres ≤ 7 := by
    cases large <;> cases isProp <;> cases pres <;> decide
  omega

private theorem bits_val [XHost] {T : TierI} {a : IArgs T RbA} (large isProp pres : Bool)
    (hpres : presUpTo a.a.block a.a.nT = pres) :
    BitVec.setWidth 32
        (if (presW T a == 0#64) = false then 4#64 ||| BitVec.ofNat 64 (bitsOf large isProp false)
          else BitVec.ofNat 64 (bitsOf large isProp false))
      = BitVec.ofNat 32 (bitsOf large isProp pres) := by
  simp only [presW, hpres]
  cases large <;> cases isProp <;> cases pres <;> simp only [bitsOf] <;> decide

/-- **The answer's records**, from the words of the five arrays (`rbOut`'s existentials instantiated). -/
private theorem out_intro [XHost] {T : TierI} {a : IArgs T RbA} {p : BlockShape} {sm : MachineData}
    {hdr mw cw rw : List (BitVec 64)} {rt' : BitVec 64}
    (hrax : sm.regs.rax.toBitVec = a.rt)
    (hl : RbLayout a.a a.rt rt' hdr mw cw rw)
    (hsh : G2.ShapeIn (rbR a.a.b a.rt hdr mw cw rw) a.a.b a.rt p)
    (hdv : Drv.ShapeIn (rbR a.a.b a.rt hdr mw cw rw) a.rt p hdr mw cw)
    (htg : RsTgt p rw) (hrf : RsFields a.a.b p rw)
    (hgs : Dgen.GShape (rbR a.a.b a.rt hdr mw cw rw) a.a.b a.rt p (hi32 hdr 3).toNat a.a.block hdr mw cw rw)
    (hroom : ∀ ms ∈ p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32)
    (hlv : ∀ r' : RState, @readBlockF2 RState T.I a.a.nPd a.a.block a.a.r0 = .ok (.ok p, r') →
      G4T.ParamLvlsAt r'.store p.lps (hi32 hdr 3).toNat) :
    ((a.rt ↦₆₄* hdr) ∗ (G2.shMembers hdr ↦₆₄* mw) ∗ (G2.shCtors hdr ↦₆₄* cw) ∗
        memRegion (G2.shCtors hdr + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length) ∗
        (shRecs hdr ↦₆₄* rw) ∗
        memRegion (shRecs hdr + BitVec.ofNat 64 (48 * a.a.nR))
          (round8 (4 * a.a.nT) + round8 (4 * a.a.nC))) ⊢
      rbOut T a.a (.ok p) sm a.rt rt' :=
  Entails.sepExists_right p (Entails.sepExists_right hdr (Entails.sepExists_right mw
    (Entails.sepExists_right cw (Entails.sepExists_right rw
      (SepProp.pure_intro ⟨rfl, hrax, hl, hsh, hdv, htg, hrf, hgs, hroom, hlv⟩)))))

section Lemma

variable [XHost] (T : TierI)

/-- The one cut of this block. -/
inductive FlagsCut | flags

def flagsCuts (nd : Nat) (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (p : BlockShape) (bits : Nat) (rt' : BitVec 64) (cw : List (BitVec 64)) : Cuts FlagsCut where
  lab | .flags => "ib_read_block__flags"
  pre | .flags => fun s => Pflags T nd a t s g p bits rt' cw
  mem | .flags => fun s m => SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 bits) g) m
  meas | .flags => fun _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem flags_region {k : Nat} (hk : XInfixAt RbCode.code k) (nd : Nat) (a : IArgs T RbA) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G T) (p : BlockShape) (bits : Nat) (rt' : BitVec 64)
    (cw : List (BitVec 64)) :
    (flagsCuts T nd a R ra t g p bits rt' cw).Region (Tgt T nd a R ra t) .flags := by
  xenter hk
  obtain rfl : rt' = g.rt := hpre.rtq
  obtain ⟨hargs, hacc⟩ := hpre.ent
  have hneed : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.1
  have harea : StackArea a.lo t.regs.rsp.toBitVec := hacc.2.2.2
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
  have hfit := hpre.fit
  have hrl := hpre.room.le2
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 80) (by omega)
  have hbase : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
    rw [hpre.sp]; bv_omega
  rw [hbase] at hsr hsw
  have hwbx : WrOK s.regs.rbx.toBitVec 72 := by
    rw [hpre.rbx]
    exact hwr.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  have hhl : g.hdr.length = 9 := hpre.hdr.len
  have hmod : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
    rw [hpre.sp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hsn : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by
    have := s.regs.rsp.toBitVec.isLt
    have := a.lo.isLt
    omega
  have hub : s.regs.rsp.toBitVec.toNat + 72 < 2 ^ 64 := by
    have := harea.2.1
    omega
  have hlo : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [TMem, Frm, Core]
  rw [← hpre.rbx]
  xrun hk
  xend
  have hl := hpre.stands.layout
  have htop := hl.top
  have hrtlt := g.rt.isLt
  have hrtle := hpre.rtle
  have hnml : g.nw.length = a.a.nT := hpre.nm.1
  have hbits := hpre.bits
  have hword : g.hdr.set 3 (putW (g.hdr.getD 3 0#64) 0 Width.W32
        (BitVec.setWidth 32
          (if (presW T a == 0#64) = false then 4#64 ||| BitVec.ofNat 64 bits
            else BitVec.ofNat 64 bits)))
      = hdrFin g.hdr (bitsOf p.large p.isProp (presUpTo a.a.block a.a.nT)) := by
    rw [hbits, bits_val (T := T) (a := a) p.large p.isProp (presUpTo a.a.block a.a.nT) rfl,
      putW_halves _ _ (bitsOf_lt _ _ _), hdrFin]
  rw [hpre.rbx, hword, hpre.csw] at hm
  have hgrown : g.rt.toNat - (rt5 a).toNat = round8 (4 * a.a.nC) := by
    have := hl.top; omega
  rw [hgrown] at hm
  have hm2 := SepProp.Satisfies.mono
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ib_region (nmA a) g.nw (by omega))))))))))
    hm
  rw [hnml] at hm2
  have hlv : ∀ r' : RState, @readBlockF2 RState T.I a.a.nPd a.a.block a.a.r0 = .ok (.ok p, r') →
      G4T.ParamLvlsAt r'.store p.lps
        (hi32 (hdrFin g.hdr (bitsOf p.large p.isProp (presUpTo a.a.block a.a.nT))) 3).toNat := by
    intro r' hr'
    rw [hargs.2.2.1.2, hpre.run] at hr'
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr'
    subst hr'
    exact hpre.stands.plv
  have helim : (lo32 (hdrFin g.hdr (bitsOf p.large p.isProp (presUpTo a.a.block a.a.nT))) 2).toNat = p.elim := by
    have h2 : (hdrFin g.hdr (bitsOf p.large p.isProp (presUpTo a.a.block a.a.nT))).getD 2 0#64 = g.hdr.getD 2 0#64 := by
      unfold hdrFin
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
    simp only [lo32, h2]
    exact hpre.elim
  have hbtop : a.a.b.top ≤ a.a.b.bw.length := hargs.2.2.1.1.2.2.2.2.2.1
  have hgs := RbTail.gshape_of_parts hpre.stands.drv hpre.stands.tgt hpre.stands.rsf hpre.stands.blk
    hpre.stands.hlps hpre.stands.ctor0 hpre.stands.mlps hpre.stands.cs hpre.stands.csl hbtop helim
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (.ok p) g.σ g.x g.φ g.rt ?_ ?_ ?_ ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 80#64 = _
    rw [hpre.sp]; bv_omega
  · exact hpre.df
  · exact ⟨rfl, rfl, rfl, rfl, hpre.r14, hpre.r15⟩
  · exact hpre.kept
  · exact ⟨hpre.run, ⟨p, rfl, hpre.stands.live.1, hpre.stands.live.2.1, hpre.stands.live.2.2, hpre.stands.cvr⟩,
      hpre.repG, hpre.geoG, hpre.kaccG, hpre.ext, hpre.φleG, hpre.ext_pk, by omega, hpre.rooms⟩
  · show m ⊨ _
    rw [hpre.sp]
    refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (out_intro hpre.rbx hl hpre.stands.shape hpre.stands.drv hpre.stands.tgt
          hpre.stands.rsf hgs hpre.stands.room hlv)))))))) ?_
    rw [hl.ms, hl.cs, hl.rs,
      show a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC) + BitVec.ofNat 64 (48 * a.a.nR)
          = nmA a from by rw [add_ofNat_add],
      nm_split (nmA a) a.a.nT a.a.nC (by omega),
      show nmA a + BitVec.ofNat 64 (round8 (4 * a.a.nT)) = rt5 a from by
        show a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR) +
          BitVec.ofNat 64 (round8 (4 * a.a.nT)) = _
        rw [add_ofNat_add],
      frame_back hlo hub]
    xsep hm2

theorem flags_runs {k nd : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_read_block k)
    {a : IArgs T RbA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {p : BlockShape}
    {bits : Nat} {rt' : BitVec 64} {cw : List (BitVec 64)}
    (hpre : Pflags T nd a t s g p bits rt' cw)
    (hmem : SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 bits) g) s.dmem) :
    Runs (Kraken.Labels.label! "ib_read_block__flags") s (Tgt T nd a R ra t) := by
  rw [← RbCode.code_eq_text] at hk
  exact (flagsCuts T nd a R ra t g p bits rt' cw).runs_label
    (fun | .flags => flags_region T hk nd a R ra t g p bits rt' cw) .flags rfl hpre hmem

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
