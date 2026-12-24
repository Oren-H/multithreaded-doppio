import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-! ## Pure helpers -/

omit [XHost] in
private theorem r2a_gsK (fw : List (BitVec 64)) (v : BitVec 64) {i j : Nat} (h : i ≠ j) :
    (fw.set i v).getD j 0 = fw.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
private theorem r2a_gs_selfK (fw : List (BitVec 64)) (v : BitVec 64) {i : Nat} (h : i < fw.length) :
    (fw.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The order's length. -/
private theorem r2a_ol_lenK {t : MachineData} (x : HArgs hoistV) (hargs : (hoistC hoistV).args x t) :
    (olOf x).length = x.o.m := by
  have h := hargs.2.2.2.1
  simp only [olOf, List.length_map, List.length_take]
  omega

/-- Every index of the order is a record. -/
private theorem r2a_ol_ltK {t : MachineData} (x : HArgs hoistV) (hargs : (hoistC hoistV).args x t) :
    ∀ c ∈ olOf x, c < x.all.size := by
  intro c hc
  simp only [olOf, List.mem_map] at hc
  obtain ⟨w, hw, rfl⟩ := hc
  obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
  have hjm : j < x.o.m := by simp only [List.length_take] at hj; omega
  have := hargs.2.2.2.2 j hjm
  rw [List.getElem_take] at hjw
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [List.length_take] at hj; omega),
    Option.getD_some, hjw] at this
  exact this

/-- The records' count. -/
private theorem r2a_xs_sizeK {t : MachineData} (x : HArgs hoistV) (hargs : (hoistC hoistV).args x t) :
    (xsOf x).size = x.o.m := by
  rw [xsOf, ofOrder_size _ _ (r2a_ol_ltK x hargs), r2a_ol_lenK x hargs]

private theorem r2a_opCK (x : HArgs hoistV) {o : Nat} (ho : o < (opsL x).length) :
    isNatOpH x.st (xsOf x)[opI x o]! = some (opC x (opI x o)) ∧ opkF x.st (xsOf x) (opI x o) < 15 ∧
      opC x (opI x o) = opName (opkF x.st (xsOf x) (opI x o)) := by
  have hmem : opI x o ∈ opsL x := by
    simp only [opI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some]
    exact List.getElem_mem ho
  have hs := (List.mem_filter.1 hmem).2
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨gn, hg, rfl⟩ := isNatOpH_opName hc
  have hk := opkF_of hc hg
  refine ⟨?_, by rw [hk]; exact hg, rfl⟩
  rw [hc, opC, hk]

private theorem r2a_cellsK (x : HArgs hoistV) :
    x.o.cells = (olOf x).map (BitVec.ofNat 32) ++ x.o.cells.drop x.o.m := by
  simp only [olOf, List.map_map]
  have : (BitVec.ofNat 32 ∘ fun (c : BitVec 32) => c.toNat) = id := by
    funext c; simp
  rw [this, List.map_id, List.take_append_drop]

/-- No bit of HAS: no target. -/
private theorem r2a_no_targetK (x : HArgs hoistV) (im : FImg) (tg : Std.HashMap Nat Nat) (ob : Nat)
    (htg : TgAt x im tg ob) (h15 : (opsL x).length ≤ 15) (h20 : im.fw.getD 20 0 = 0) :
    ∀ q : Nat, tg[q]? = none := by
  obtain ⟨-, hval, ⟨has, hh, hbits⟩, -⟩ := htg
  intro q
  cases hq : tg[q]? with
  | none => rfl
  | some tq =>
    exfalso
    obtain ⟨-, -, o', -, ho', hot⟩ := hval q tq hq
    have hb := (hbits o').2 ⟨ho', q, by rw [hq, hot]⟩
    have hlt : has < 2 ^ 64 := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases hbi : has.testBit i with
      | false => rfl
      | true =>
        exfalso
        have := ((hbits i).1 hbi).1
        omega
    have h0 : has = 0 := by
      rw [h20] at hh
      have := congrArg BitVec.toNat hh
      have h0' : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0', BitVec.toNat_ofNat] at this
      omega
    rw [h0, Nat.zero_testBit] at hb
    cases hb

omit [XHost] in
private theorem r2a_isEmptyK (tg : Std.HashMap Nat Nat) (h : ∀ q : Nat, tg[q]? = none) : tg.isEmpty = true := by
  rw [Std.HashMap.isEmpty_iff_forall_not_mem]
  intro q hq
  rw [Std.HashMap.mem_iff_isSome_getElem?, h q] at hq
  cases hq

/-! ## The frame words under a store at a word of H2 (17 ROOM, 21 DCNT, 30 o, 31 gi) -/

/-- The image with the frame words `fw`. -/
abbrev r2a_wfK (im : FImg) (fw : List (BitVec 64)) : FImg := ⟨fw, im.ixs, im.ts, im.os, im.vs, im.sk, im.cs⟩

private theorem r2a_fixC_setK {x : HArgs hoistV} {g : Geo} {fw : List (BitVec 64)} (h : FixC x g fw) {i : Nat}
    (v : BitVec 64) (h1 : 17 ≤ i) (h2 : i ≤ 31) : FixC x g (fw.set i v) := by
  unfold FixC FixA FixL at *
  simp (disch := omega) only [r2a_gsK, List.length_set]
  exact h

private theorem r2a_h2T_setK {x : HArgs hoistV} {g : Geo} {im : FImg} (h : H2T x g im) {i : Nat}
    (v : BitVec 64) (h1 : 17 ≤ i) (h2 : i ≤ 31) (h3 : i ≠ 18) : H2T x g (r2a_wfK im (im.fw.set i v)) := by
  unfold H2T IXAt FPAt OpsAt at *
  simp (disch := omega) only [r2a_gsK]
  exact h

private theorem r2a_tgAt_setK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob : Nat}
    (h : TgAt x im tg ob) {i : Nat} (v : BitVec 64) (h1 : i ≠ 19) (h2 : i ≠ 20) :
    TgAt x (r2a_wfK im (im.fw.set i v)) tg ob := by
  unfold TgAt at *
  simp (disch := omega) only [r2a_gsK]
  exact h

private theorem r2a_tgAt_monoK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob ob' : Nat}
    (h : TgAt x im tg ob) (hle : ob ≤ ob') : TgAt x im tg ob' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun q t hq => ?_, h3, h4⟩
  obtain ⟨a, b, o', ho', c⟩ := h2 q t hq
  exact ⟨a, b, o', by omega, c⟩

private theorem r2a_idle_setK {x : HArgs hoistV} {g : Geo} {im : FImg} (h : Idle x g im) {i : Nat} (v : BitVec 64)
    (h1 : i ≠ 17) (h2 : i ≠ 21) (h3 : i ≠ 22) : Idle x g (r2a_wfK im (im.fw.set i v)) := by
  unfold Idle at *
  simp (disch := omega) only [r2a_gsK]
  exact h

private theorem r2a_base_setK {x : HArgs hoistV} {g : Geo} {im : FImg} {t s : MachineData} (h : Base x g im t s)
    {i : Nat} (v : BitVec 64) (h1 : 17 ≤ i) (h2 : i ≤ 31) : Base x g (r2a_wfK im (im.fw.set i v)) t s :=
  ⟨h.1, r2a_fixC_setK h.2.1 v h1 h2, h.2.2.1, h.2.2.2⟩

omit [XHost] in
private theorem r2a_off8K (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c).toNat = 8 * n + c := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-! ## The region of `h2Op` -/

set_option maxHeartbeats 4000000 in
theorem r_h2OpK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.h2Op g im og) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨hbase, hh2t, hole, h30, htg, hvis, hidle, hcs, h12, hgoal⟩ := hpre
  have hbase' := hbase
  obtain ⟨hcom, hfix, hgeo, hlen⟩ := hbase'
  have hfl : im.fw.length = 79 := hfix.1.1
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := hcom
  have hdr : RdOK depsA 120 := hacc.2.2.2.2
  have hops := hh2t.2.2
  obtain ⟨hopl, h18, hopw⟩ := hops
  have hopl' : (opsL x).length ≤ 15 := hopl
  have hxs := r2a_xs_sizeK x hargs
  simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
  have e30 : im.fw.getD 30 0#64 = BitVec.ofNat 64 og.o := h30
  have e18 : im.fw.getD 18 0#64 = BitVec.ofNat 64 (opsL x).length := h18
  have hl64 : (opsL x).length < 2 ^ 64 := by omega
  have ho64 : og.o < 2 ^ 64 := by omega
  have E0 := fun (_ : Unit) => (⟨⟨hx34, hole, h30, hcs, h12, hsp, h14, h15, hdf⟩, ⟨hm6, hmn, hn28, ht30, hopl, h18,
      hopl', hxs, e30⟩, ⟨e18, hl64, ho64⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
  clear hx34 hole h30 hcs h12 hsp h14 h15 hdf hm6 hmn hn28 ht30 hopl h18 hopl' hxs e30 e18 hl64 ho64
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _)) (by xent) (fun F0 hF0 => ?_)
  xrun hk
  all_goals subst hF0
  all_goals refine match E0 () with
    | ⟨⟨hx34, hole, h30, hcs, h12, hsp, h14, h15, hdf⟩, ⟨hm6, hmn, hn28, ht30, hopl, h18, hopl', hxs,
              e30⟩, ⟨e18, hl64, ho64⟩⟩ => ?_
  ·
    rename_i hne
    rw [e30, e18] at hne
    have hne' : og.o ≠ (opsL x).length := by
      intro h; rw [h] at hne; simp at hne
    have hlt : og.o < (opsL x).length := by omega
    have hoo : og.o < 15 := by omega
    obtain ⟨h48, h63⟩ := hopw og.o hlt
    rw [e30]
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _)) (by xent) (fun F0 hF0 => ?_)
    xrun hk
    all_goals subst hF0
    have i48 := r2a_off8K og.o 384 (by omega) (by omega)
    simp only [i48, show (8 * og.o + 384) / 8 = 48 + og.o by omega]
    have hget : (opsL x)[og.o]? = some (opI x og.o) := by
      simp only [opI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    obtain ⟨hcop, -, -⟩ := r2a_opCK x hlt
    have hgoal' : hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) (og.o + 1)
        (restDeps x.st (xsOf x) (opI x og.o) (opC x (opI x og.o)) 0 og.tg) := by
      rw [hgoal]
      apply restOps_cons
      · rw [hxs]; exact hget
      · exact hcop
    xcut (.h2G g (r2a_wfK im (im.fw.set 31 0)) ⟨og.o, 0, og.tg⟩)
    · refine ⟨r2a_base_setK hbase 0 (by omega) (by omega), r2a_h2T_setK hh2t 0 (by omega) (by omega) (by omega),
        ⟨hlt, ?_, ?_, Nat.zero_le _⟩,
        r2a_tgAt_setK (r2a_tgAt_monoK htg (by omega)) 0 (by omega) (by omega), hvis,
        r2a_idle_setK hidle 0 (by omega) (by omega) (by omega), hcs, h12, h48, hgoal'⟩
      · show (im.fw.set 31 0).getD 30 0 = _
        rw [r2a_gsK _ _ (by omega)]; exact h30
      · show (im.fw.set 31 0).getD 31 0 = _
        rw [r2a_gs_selfK _ _ (by omega)]; rfl
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      xnormt
      xsep hm
    · omega
  ·
    rename_i heq h20
    rw [e30, e18] at heq
    have hoeq : og.o = (opsL x).length := by
      have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
    have h20' : im.fw.getD 20 0 = 0 := h20
    have hnt := r2a_no_targetK x im og.tg og.o htg hopl' h20'
    have htgt : hoistTargetsH x.st (xsOf x) = og.tg := by
      have hoeq' : og.o = (opsF x.st (xsOf x) x.o.m).length := hoeq
      rw [hgoal]; apply restOps_end; rw [hxs]; omega
    xcut (.ret g im (olOf x))
    · refine ⟨hbase, r2a_ol_lenK x hargs, r2a_ol_ltK x hargs, ?_, ?_⟩
      · show xsOf x = (if (hoistTargetsH x.st (xsOf x)).isEmpty then xsOf x
          else applyHoistH (xsOf x) (hoistTargetsH x.st (xsOf x)))
        rw [htgt, r2a_isEmptyK _ hnt, ite_eq_left rfl]
      · rw [hcs]; exact r2a_cellsK x
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      xnormt
      xsep hm
    · omega
  ·
    rename_i heq _ _
    rw [e30, e18] at heq
    have hoeq : og.o = (opsL x).length := by
      have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
    have htgt : hoistTargetsH x.st (xsOf x) = og.tg := by
      have hoeq' : og.o = (opsF x.st (xsOf x) x.o.m).length := hoeq
      rw [hgoal]; apply restOps_end; rw [hxs]; omega
    obtain ⟨⟨-, hf0, hf1, -, -, -, -⟩, -, -, -, -, -, -, -, hf15, -, -⟩ := hfix
    xcut (.copy g im og.tg)
    · refine ⟨hbase, hh2t, by rw [← hoeq]; exact htg, htgt.symm, hcs, by simp, hf1, hf15, hf0, by simp⟩
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      xnormt
      xsep hm
    · omega

/-! ## The region of `h2G` -/

private theorem r2a_rd_bytesRO_inK {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦ᵣ bs) ∗ F) (hk : (ea - a).toNat = off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemRd (Satisfies P) ea w (wordOfBytes w ((bs.drop off).take w.bytes)) := by
  rw [X86WP.eq_add_of_toNat hk]; exact MemRd.of_bytesRO_at h hoff

attribute [local xside] r2a_rd_bytesRO_inK

/-- A load inside read-only bytes at `base + b + c + 1` (the form of `movzbl 1(%rcx,%rsi)`), the offset
`(b + c + 1).toNat` (the copy above does not cancel the base of a three-term sum). -/
private theorem r2a_rd_bytesRO_idxK {P F : SepProp} {a b c ea : BitVec 64} {bs : List (BitVec 8)} {w : Width}
    (h : P ⊢ (a ↦ᵣ bs) ∗ F) (he : ea = a + b + c + 1#64) (hoff : (b + c + 1#64).toNat + w.bytes ≤ bs.length) :
    X86WP.MemRd (Satisfies P) ea w (wordOfBytes w ((bs.drop (b + c + 1#64).toNat).take w.bytes)) := by
  have e : a + b + c + 1#64 = a + BitVec.ofNat 64 (b + c + 1#64).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; simp only [BitVec.add_assoc]
  rw [he, e]; exact MemRd.of_bytesRO_at h hoff

attribute [local xside] r2a_rd_bytesRO_idxK

omit [XHost] in
private theorem r2a_getD_memK {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h

omit [XHost] in
private theorem r2a_getD_someK {l : List Nat} {i : Nat} (h : i < l.length) : l[i]? = some (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem r2a_opI_ltK (x : HArgs hoistV) {o : Nat} (ho : o < (opsL x).length) : opI x o < x.o.m := by
  have hm : opI x o ∈ opsL x := r2a_getD_memK ho
  simp only [opsL, opsF, List.mem_filter, List.mem_range] at hm
  exact hm.1

omit [XHost] in
/-- Both stacks empty: the cells of STK of length `R0`. -/
private theorem r2a_stk0K {R0 : Nat} {sk : List (BitVec 32)} (h : sk.length = R0) : StkOK R0 sk [] [] :=
  ⟨h, by simp, by simp, by simp [← h], by simp, by simp⟩

/-- STK's first cell is writable (the room is not zero). -/
private theorem r2a_stk_wrK {x : HArgs hoistV} {g : Geo} (hHw : WrOK (hiOf x).hb (hxOf x)) (hgeo : GeoOK x g)
    (hR : 1 ≤ R0Of x g) : WrOK (aS x g) 4 := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  refine hHw.within ?_
  have hg := hgeo.2.2.2
  have e : (aS x g - (hiOf x).hb).toNat = sOff x.o.m g := by
    simp only [aS]
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    simp only [sOff] at hg ⊢
    omega
  rw [e]
  simp only [sOff, R0Of, r10Of] at hg hR ⊢
  omega

omit [XHost] in
/-- A base plus two numbers plus one, folded into one number (the address of `movzbl 1(%rcx,%rsi)`). -/
private theorem r2a_fold3K (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n + 1#64 = a + BitVec.ofNat 64 (m + n + 1) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

attribute [local xnorm] r2a_fold3K

omit [XHost] in
private theorem r2a_wob8K (a : BitVec 8) : (wordOfBytes .W8 [a]).toNat = a.toNat := by
  unfold wordOfBytes Int.ofBytes
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Width.bits]
  rw [BitVec.toNat_ofInt]
  have ha := a.isLt
  simp only [UInt8.toNat_ofBitVec, Int.zero_mul, Int.zero_add]
  omega

omit [XHost] in
/-- The byte `movzbl` loads at `j`, as the 64-bit register sees it. -/
private theorem r2a_byteK (bs : List (BitVec 8)) {j : Nat} (h : j < bs.length) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((bs.drop j).take 1))) =
      BitVec.ofNat 64 (bs.getD j 0).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, r2a_wob8K, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]
  have := (bs[j]).isLt
  omega

set_option maxHeartbeats 4000000 in
theorem r_h2GK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.h2G g im og) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨hbase, hh2t, hopat, htg, hvis, hidle, hcs, h12, hbx, hgoal⟩ := hpre
  have hbase' := hbase
  obtain ⟨hcom, hfix, hgeo, hlen⟩ := hbase'
  have hfl : im.fw.length = 79 := hfix.1.1
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := hcom
  have hdr : RdOK depsA 120 := hacc.2.2.2.2
  have hdl : depsBytes.length = 120 := depsBytes_length
  have hops := hh2t.2.2
  obtain ⟨hopl, h18, hopw⟩ := hops
  have hopl' : (opsL x).length ≤ 15 := hopl
  have hxs := r2a_xs_sizeK x hargs
  obtain ⟨hlt, h30, h31, hgile⟩ := hopat
  have hoo : og.o < 15 := by omega
  obtain ⟨h48, h63⟩ := hopw og.o hlt
  obtain ⟨hcop, hk15, hcname⟩ := r2a_opCK x hlt
  have e30 : im.fw.getD 30 0#64 = BitVec.ofNat 64 og.o := h30
  simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _)) (by xent) (fun F0 hF0 => ?_)
  xstep 2
  all_goals subst hF0
  rw [e30]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _)) (by xent) (fun F0 hF0 => ?_)
  xstep 2
  all_goals subst hF0
  have i504 := r2a_off8K og.o 504 (by omega) (by omega)
  have e63 : im.fw.getD (63 + og.o) 0#64 = BitVec.ofNat 64 (opkF x.st (xsOf x) (opI x og.o)) := h63
  simp only [i504, show (8 * og.o + 504) / 8 = 63 + og.o by omega]
  rw [e63]
  generalize hG : opkF x.st (xsOf x) (opI x og.o) = G at hk15 hcname ⊢
  have eoff : (BitVec.ofNat 64 G * 8#64).toNat = 8 * G := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have ecnt := r2a_byteK depsBytes (j := 8 * G) (by omega)
  have hcntG := depsBytes_count G hk15
  rw [hcntG] at ecnt
  have hrowG := natOpDeps_rows G hk15
  rw [← hcname] at hrowG
  have hlenG : (natOpDeps (opC x (opI x og.o))).length = (depsRows.getD G []).length := by
    rw [hrowG, List.length_map]
  have hrl7 := depsRows_len G hk15
  have e31 : im.fw.getD 31 0#64 = BitVec.ofNat 64 og.gi := h31
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (depsA ↦ᵣ depsBytes)) (by xent) (fun F0 hF0 => ?_)
  xstep 4
  all_goals subst hF0
  simp only [eoff, ecnt]
  rw [e31]
  xstep 1
  ·
    rename_i hb
    have hgi : og.gi = (depsRows.getD G []).length := by
      have := congrArg BitVec.toNat hb; simp only [BitVec.toNat_ofNat] at this; omega
    clear hdl ecnt hcntG
    xrun hk
    have hgoal' : hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) (og.o + 1) og.tg := by
      rw [hgoal, restDeps_end _ _ _ _ _ _ (by omega)]
    xcut (.h2Op g (r2a_wfK im (im.fw.set 30 (im.fw.getD 30 0 + 1))) ⟨og.o + 1, 0, og.tg⟩)
    · refine ⟨r2a_base_setK hbase _ (by omega) (by omega), r2a_h2T_setK hh2t _ (by omega) (by omega) (by omega),
        hlt, ?_, r2a_tgAt_setK htg _ (by omega) (by omega), hvis,
        r2a_idle_setK hidle _ (by omega) (by omega) (by omega), hcs, h12, hgoal'⟩
      show (im.fw.set 30 (im.fw.getD 30 0 + 1)).getD 30 0 = _
      rw [r2a_gs_selfK _ _ (by omega), h30, BitVec.ofNat_add]
      rfl
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      xnormt
      xsep hm
    · omega
  ·
    rename_i hb
    have hgi : og.gi < (depsRows.getD G []).length := by
      have h1 : og.gi ≠ (depsRows.getD G []).length := by
        intro h; rw [h] at hb; simp at hb
      omega
    have em8 : BitVec.ofNat 64 G * 8#64 = BitVec.ofNat 64 (8 * G) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hrd1f : RdOK (depsA + BitVec.ofNat 64 (8 * G + og.gi + 1)) 1 :=
      RdOK.within hdr (by rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
    have hrd1 : RdOK (depsA + BitVec.ofNat 64 (8 * G) + BitVec.ofNat 64 og.gi + 1#64) 1 := by
      rw [r2a_fold3K]; exact hrd1f
    have eoffB : (BitVec.ofNat 64 (8 * G + og.gi + 1)).toNat = 8 * G + 1 + og.gi := by
      simp only [BitVec.toNat_ofNat]; omega
    have hent := depsBytes_entry G hk15 og.gi hgi
    have ebyte := r2a_byteK depsBytes (j := 8 * G + 1 + og.gi) (by omega)
    have ebyte' : BitVec.ofNat 64 (depsBytes.getD (8 * G + 1 + og.gi) 0).toNat =
        BitVec.ofNat 64 ((depsRows.getD G []).getD og.gi 0) := by rw [hent]
    rw [ebyte'] at ebyte
    clear ecnt hcntG hent ebyte'
    have hmem : (depsRows.getD G []).getD og.gi 0 ∈ depsRows.getD G [] := r2a_getD_memK hgi
    have hg15 := depsRows_lt G hk15 _ hmem
    have hdep : (natOpDeps (opC x (opI x og.o)))[og.gi]? =
        some (opName ((depsRows.getD G []).getD og.gi 0)) := by
      rw [hrowG, List.getElem?_map, r2a_getD_someK hgi]; rfl
    generalize hgg : (depsRows.getD G []).getD og.gi 0 = g' at hg15 hdep ebyte
    try rw [em8]
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (depsA ↦ᵣ depsBytes)) (by xent) (fun F0 hF0 => ?_)
    xstep 1
    all_goals subst hF0
    simp only [eoffB, ebyte]
    have efw : ∀ v : BitVec 64, (im.fw.set 31 v).getD (33 + g') 0#64 =
        BitVec.ofNat 64 (enc (fpF x.st (xsOf x) x.o.m [] g')) :=
      fun v => (r2a_gsK im.fw v (by omega)).trans (hh2t.2.1 g' hg15)
    xstep 3
    have i264 := r2a_off8K g' 264 (by omega) (by omega)
    simp only [i264, show (8 * g' + 264) / 8 = 33 + g' by omega, efw]
    generalize hfp : fpF x.st (xsOf x) x.o.m [] g' = fp
    have hgnd : gndFH x.st (xsOf x) (opName g') = fp := by rw [gnd_opName, hxs, hfp]
    clear hdl ebyte
    rcases fp with _ | j0
    ·
      have hskip : ∀ j, gndFH x.st (xsOf x) (opName g') = some j → j ≤ opI x og.o := by
        intro j hj; rw [hgnd] at hj; simp at hj
      have hgoal' : hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) (og.o + 1)
          (restDeps x.st (xsOf x) (opI x og.o) (opC x (opI x og.o)) (og.gi + 1) og.tg) := by
        rw [hgoal, restDeps_cons _ _ _ _ _ _ hdep, depStep_skip _ _ _ _ _ hskip]
      simp only [enc]
      xrun hk
      xcut (.h2G g (r2a_wfK im (im.fw.set 31 (BitVec.ofNat 64 og.gi + 1#64))) ⟨og.o, og.gi + 1, og.tg⟩)
      · refine ⟨r2a_base_setK hbase _ (by omega) (by omega), r2a_h2T_setK hh2t _ (by omega) (by omega) (by omega),
          ⟨hlt, ?_, ?_, ?_⟩, r2a_tgAt_setK htg _ (by omega) (by omega), hvis,
          r2a_idle_setK hidle _ (by omega) (by omega) (by omega), hcs, h12, hbx, hgoal'⟩
        · show (im.fw.set 31 _).getD 30 0 = _
          rw [r2a_gsK _ _ (by omega)]; exact h30
        · show (im.fw.set 31 _).getD 31 0 = _
          rw [r2a_gs_selfK _ _ (by omega), BitVec.ofNat_add]
        · show og.gi + 1 ≤ (natOpDeps (opC x (opI x og.o))).length
          omega
      · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
        xnormt
        xsep hm
      · omega
    ·
      have hj0 : j0 < x.o.m := by
        unfold fpF at hfp
        cases hf : findN? x.st (opName g') with
        | none => rw [hf] at hfp; simp at hfp
        | some n => rw [hf] at hfp; exact (ixF_le hfp).2 rfl
      simp only [enc]
      xstep 2
      ·
        have hz : BitVec.ofNat 64 (j0 + 1) = 0#64 := by assumption
        exfalso
        have hz' := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at hz'
        omega
      have hiM := r2a_opI_ltK x hlt
      have hsub : BitVec.ofNat 64 (j0 + 1) - 1#64 = BitVec.ofNat 64 j0 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      xstep 3
      ·
        have hc : s.regs.rbx.toBitVec.ult (BitVec.ofNat 64 (j0 + 1) - 1#64) = false := by assumption
        rw [hbx, hsub] at hc
        have hle : j0 ≤ opI x og.o := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc; omega
        have hskip : ∀ j, gndFH x.st (xsOf x) (opName g') = some j → j ≤ opI x og.o := by
          intro j hj; rw [hgnd, Option.some.injEq] at hj; omega
        have hgoal' : hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) (og.o + 1)
            (restDeps x.st (xsOf x) (opI x og.o) (opC x (opI x og.o)) (og.gi + 1) og.tg) := by
          rw [hgoal, restDeps_cons _ _ _ _ _ _ hdep, depStep_skip _ _ _ _ _ hskip]
        xcut (.h2G g (r2a_wfK im (im.fw.set 31 (BitVec.ofNat 64 og.gi + 1#64))) ⟨og.o, og.gi + 1, og.tg⟩)
        · refine ⟨r2a_base_setK hbase _ (by omega) (by omega), r2a_h2T_setK hh2t _ (by omega) (by omega) (by omega),
            ⟨hlt, ?_, ?_, ?_⟩, r2a_tgAt_setK htg _ (by omega) (by omega), hvis,
            r2a_idle_setK hidle _ (by omega) (by omega) (by omega), hcs, h12, hbx, hgoal'⟩
          · show (im.fw.set 31 _).getD 30 0 = _
            rw [r2a_gsK _ _ (by omega)]; exact h30
          · show (im.fw.set 31 _).getD 31 0 = _
            rw [r2a_gs_selfK _ _ (by omega), BitVec.ofNat_add]
          · show og.gi + 1 ≤ (natOpDeps (opC x (opI x og.o))).length
            omega
        · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
          xnormt
          xsep hm
        · omega
      have hc : s.regs.rbx.toBitVec.ult (BitVec.ofNat 64 (j0 + 1) - 1#64) = true := by assumption
      rw [hbx, hsub] at hc
      have hgt : opI x og.o < j0 := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hc; omega
      have e17 : ∀ v : BitVec 64, (im.fw.set 31 v).getD 17 0#64 = BitVec.ofNat 64 (R0Of x g) :=
        fun v => (r2a_gsK im.fw v (by omega)).trans hidle.1
      xstep 1
      try simp only [e17]
      xstep 2
      ·
        xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
      have hc2 : (BitVec.ofNat 64 (R0Of x g) == 0#64) = false := by assumption
      have hR32 : R0Of x g ≤ 2 ^ 32 := by unfold R0Of r10Of; omega
      have hR1 : 1 ≤ R0Of x g := by
        rcases Nat.eq_zero_or_pos (R0Of x g) with h0 | h0
        · rw [h0] at hc2; simp at hc2
        · omega
      have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
      have hHw : WrOK (hiOf x).hb (hxOf x) := by
        have := hacc.2.2.2.1; rw [hzero, List.length_replicate] at this; exact this
      have hsklen : im.sk.length = R0Of x g := hlen.2.2.2.2.1
      have hR12 : WrOK s.regs.r12.toBitVec 4 := by rw [h12]; exact r2a_stk_wrK hHw hgeo hR1
      have a12 : (s.regs.r12.toBitVec - aS x g).toNat = 0 := by rw [h12, BitVec.sub_self]; rfl
      have aD : (s.regs.r12.toBitVec - aS x g).toNat / 4 = 0 := by rw [a12]
      have hdec : BitVec.ofNat 64 (R0Of x g) - 1#64 = BitVec.ofNat 64 (R0Of x g - 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hj32 : j0 < 2 ^ 32 := by omega
      have hsw : BitVec.setWidth 32 (BitVec.ofNat 64 j0) = BitVec.ofNat 32 j0 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have h21z : im.fw.getD 21 0#64 = 0#64 := hidle.2.1
      have e21 : ∀ v w : BitVec 64, ((im.fw.set 31 v).set 17 w).getD 21 0#64 = 0#64 := fun v w =>
        (r2a_gsK (im.fw.set 31 v) w (by omega)).trans ((r2a_gsK im.fw v (by omega)).trans h21z)
      have e01 : (0#64 + 1#64 : BitVec 64) = 1#64 := by decide
      have hstk1 := stk_pushD (r2a_stk0K hsklen) (by simp only [List.length_nil]; omega) hj32
      have hDG : DfsGoal x ⟨og.o, og.gi + 1, og.tg⟩ og.tg [j0].toArray := by
        unfold DfsGoal
        intro r hr
        have hr' : DfsR (opI x og.o) (edgeFH x.st (xsOf x)) og.tg #[j0] r := hr
        show hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) (og.o + 1)
          (restDeps x.st (xsOf x) (opI x og.o) (opC x (opI x og.o)) (og.gi + 1) r)
        rw [hgoal, restDeps_cons _ _ _ _ _ _ hdep, depStep_dfs _ _ _ _ _ hgnd hgt, dfsR_dfsW hr']
      simp only [hsub]
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_frame
        (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
        (by xent) (fun F0 hF0 => ?_)
      xrun hk
      all_goals subst hF0
      try simp only [e21]
      try simp only [hdec]
      try simp only [aD]
      try simp only [hsw]
      try simp only [e01]
      xcut (.dfs g ⟨((im.fw.set 31 (BitVec.ofNat 64 og.gi + 1#64)).set 17
          (BitVec.ofNat 64 (R0Of x g - 1))).set 21 1#64, im.ixs, im.ts, im.os, im.vs,
          im.sk.set 0 (BitVec.ofNat 32 j0), im.cs⟩ ⟨og.o, og.gi + 1, og.tg⟩ [j0])
      · refine ⟨⟨hbase.1, r2a_fixC_setK (r2a_fixC_setK (r2a_fixC_setK hfix _ (by omega) (by omega)) _ (by omega)
            (by omega)) _ (by omega) (by omega), hgeo, ⟨hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2.1,
            by rw [List.length_set]; exact hsklen, hlen.2.2.2.2.2⟩⟩,
          r2a_h2T_setK (r2a_h2T_setK (r2a_h2T_setK hh2t _ (by omega) (by omega) (by omega)) _ (by omega) (by omega)
            (by omega)) _ (by omega) (by omega) (by omega),
          ⟨hlt, ?_, ?_, ?_⟩, by first | trivial | (show 1 ≤ og.gi + 1; omega),
          r2a_tgAt_setK (r2a_tgAt_setK (r2a_tgAt_setK htg _ (by omega) (by omega)) _ (by omega) (by omega)) _
            (by omega) (by omega),
          hvis, hcs, hbx, hstk1, ?_, ?_, ?_, ?_, ?_, hDG⟩
        · show (((im.fw.set 31 _).set 17 _).set 21 _).getD 30 0 = _
          rw [r2a_gsK _ _ (by omega), r2a_gsK _ _ (by omega), r2a_gsK _ _ (by omega)]; exact h30
        · show (((im.fw.set 31 _).set 17 _).set 21 _).getD 31 0 = _
          rw [r2a_gsK _ _ (by omega), r2a_gsK _ _ (by omega), r2a_gs_selfK _ _ (by omega), BitVec.ofNat_add]
        · show og.gi + 1 ≤ (natOpDeps (opC x (opI x og.o))).length
          omega
        · show (((im.fw.set 31 _).set 17 _).set 21 _).getD 21 0 = _
          rw [r2a_gs_selfK _ _ (by simp only [List.length_set]; omega)] <;> rfl
        · show (((im.fw.set 31 _).set 17 _).set 21 _).getD 22 0 = _
          rw [r2a_gsK _ _ (by omega), r2a_gsK _ _ (by omega), r2a_gsK _ _ (by omega)]; exact hidle.2.2
        · show (((im.fw.set 31 _).set 17 _).set 21 _).getD 17 0 = _
          rw [r2a_gsK _ _ (by omega), r2a_gs_selfK _ _ (by simp only [List.length_set]; omega)] <;> rfl
        · first
            | (rw [h12]; rfl)
            | (simp only [h12]; rfl)
            | (show s.regs.r12.toBitVec + 4#64 = _; rw [h12]; rfl)
        · first
            | exact ⟨hgt, hj0⟩
            | (intro m hm'; simp only [List.mem_singleton] at hm'; subst hm'; exact ⟨hgt, hj0⟩)
      · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
        xnormt
        xsep hm
      · simp only [dfsB, List.length_singleton]
        omega

end ConLecheX86.F2.Prove.F10.HoistC16
