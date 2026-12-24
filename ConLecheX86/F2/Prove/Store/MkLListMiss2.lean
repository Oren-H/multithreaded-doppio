import ConLecheX86.F2.Prove.Store.MkLListIn2
import ConLecheX86.F2.Prove.Store.MkLListCode2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLListIn
open_if_ns ConLecheX86.F2.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove
open ConLecheX86.F2.Prove.Store.MkLList (Args Args.v pl withWs LoopWs kid_top r9_step cand_ok internLsC2_eq
  getD_set_ne32 getD_set_self32 u64At_set_ne32 u64At_halves)
open ConLecheX86.F2.Prove.Store.MkLListRO (mkLListCR mkLListCR_pre)
open ConLecheX86.Prove.Store.MkLList (lpOf ult_succ rax_succ)

set_option linter.unusedSectionVars false

/-- A put leaves the range of the first homes. -/
theorem put_flgL (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).flg = t.flg := rfl

variable [XHost]

namespace Miss

/-! ## Words and units -/

omit [XHost] in
theorem u64At_lo (l : List (BitVec 32)) (j : Nat) : (u64At l j).extractLsb' 0 32 = l.getD j 0#32 := by
  unfold u64At
  exact BitVec.extractLsb'_append_eq_right

omit [XHost] in
theorem u64At_hi (l : List (BitVec 32)) (j : Nat) : (u64At l j).extractLsb' 32 32 = l.getD (j + 1) 0#32 := by
  unfold u64At
  exact BitVec.extractLsb'_append_eq_left

omit [XHost] in
theorem sw64_lo (a : BitVec 32) : (BitVec.setWidth 64 a).extractLsb' 0 32 = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  have := a.isLt
  omega

omit [XHost] in
theorem sw64_hi (a : BitVec 32) : (BitVec.setWidth 64 a).extractLsb' 32 32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := a.isLt
  omega

omit [XHost] in
theorem and1_toNat (r : BitVec 64) : (r &&& 1#64).toNat = r.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]

omit [XHost] in
theorem and1_zero {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : n % 2 = 0) : r &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [and1_toNat, hr, h]
  rfl

omit [XHost] in
theorem and1_even {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : r &&& 1#64 = 0#64) : n % 2 = 0 := by
  have e := congrArg BitVec.toNat h
  rw [and1_toNat, hr] at e
  exact e

omit [XHost] in
theorem add44 (a : BitVec 64) : a + 4#64 + 4#64 = a + 8#64 := by
  rw [BitVec.add_assoc]; rfl

omit [XHost] in
theorem gcnt_n (g : GenImg) (c : Nat) : ({ g with count := c } : GenImg).n = g.n := rfl

/-! ## Byte offsets into the arena from the node's address `r = B + 4 c` -/

omit [XHost] in
theorem off_w1 {B : BitVec 64} {p : Nat} (hp : p < 2 ^ 33) :
    (B + BitVec.ofNat 64 p * 4#64 + 8#64 - B).toNat = 4 * (p + 2) := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := B.isLt
  omega

omit [XHost] in
theorem off_p0 {B r : BitVec 64} {c : Nat} (h : r = B + BitVec.ofNat 64 c * 4#64) (hc : c < 2 ^ 33) :
    (r - B).toNat = 4 * c := by
  subst h
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := B.isLt
  omega

omit [XHost] in
theorem off_p4 {B r : BitVec 64} {c : Nat} (h : r = B + BitVec.ofNat 64 c * 4#64) (hc : c < 2 ^ 33) :
    (r + 4#64 - B).toNat = 4 * (c + 1) := by
  subst h
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := B.isLt
  omega

omit [XHost] in
theorem off_ix8 {B r q : BitVec 64} {c j : Nat} (h : r = B + BitVec.ofNat 64 c * 4#64) (hq : q.toNat = j)
    (hc : c + 4 + 2 * j < 2 ^ 33) : (r + q * 8#64 + 16#64 - B).toNat = 4 * (c + 4 + 2 * j) := by
  subst h
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hq]
  have := B.isLt
  omega

omit [XHost] in
/-- The top after the node: `p + 2 (2 + ceil(k/2))` units (`leaq 1(%rsi)`, `shrq`, `leaq 2(%rcx)`,
`leaq (%rdx,%rcx,2)`). -/
theorem top_new {P n : Nat} {r : BitVec 64} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 P + ((r + 1#64) >>> 1 + 2#64) * 2#64 = BitVec.ofNat 64 (P + 2 * (2 + (n + 1) / 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hr]
  omega

end Miss

open Miss

/-! ## The units of the miss path -/

omit [XHost] in
/-- The units after the miss block: the pad at `c0`, the count behind it (any value: a unit of the new node, written last),
word 1 (units `p + 2`, `p + 3`) := `k`. -/
theorem PayWs.init {us : List (BitVec 32)} {c0 p : Nat} {v : BitVec 32} {hs : List (BitVec 32)} {r : BitVec 64}
    (hr : r.toNat = hs.length) (hp : c0 ≤ p) (hp1 : p ≤ c0 + 1) (hroom : p + 4 ≤ us.length) :
    PayWs us c0 p hs 0 ((((us.set c0 0#32).set (c0 + 1) v).set (p + 2) (r.extractLsb' 0 32)).set (p + 2 + 1)
      (r.extractLsb' 32 32)) := by
  refine ⟨by simp only [List.length_set], fun j hj => ?_, fun hlt => ?_, ?_, fun j hj _ => absurd hj (Nat.not_lt_zero j)⟩
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega)]
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_self32 (by omega)]
  · rw [u64At_halves (by simp only [List.length_set]; omega)]
    apply BitVec.eq_of_toNat_eq
    rw [hr, BitVec.toNat_ofNat]
    have := r.isLt
    omega

omit [XHost] in
/-- The units after the copy of the 64-bit word of handles `2 j`, `2 j + 1` (units `p + 4 + 2 j`, `p + 5 + 2 j`). -/
theorem PayWs.step2 {us L : List (BitVec 32)} {c0 p : Nat} {hs : List (BitVec 32)} {j : Nat}
    (hL : PayWs us c0 p hs (2 * j) L) (hp : c0 ≤ p) (hc : p + 4 + 2 * j + 1 < L.length) :
    PayWs us c0 p hs (2 * (j + 1))
      ((L.set (p + 4 + 2 * j) ((u64At hs (2 * j)).extractLsb' 0 32)).set (p + 4 + 2 * j + 1)
        ((u64At hs (2 * j)).extractLsb' 32 32)) := by
  refine ⟨by simp only [List.length_set]; exact hL.len, fun i hi => ?_, fun hlt => ?_, ?_, fun i hi hi2 => ?_⟩
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]; exact hL.old i hi
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]; exact hL.pad hlt
  · rw [u64At_set_ne32 (by omega) (by omega), u64At_set_ne32 (by omega) (by omega)]; exact hL.w1
  · by_cases h1 : i = 2 * j + 1
    · subst h1
      rw [show p + 4 + (2 * j + 1) = p + 4 + 2 * j + 1 by omega,
        getD_set_self32 (by simp only [List.length_set]; omega), u64At_hi]
    · rw [getD_set_ne32 (by omega)]
      by_cases h0 : i = 2 * j
      · subst h0
        rw [getD_set_self32 (by omega), u64At_lo]
      · rw [getD_set_ne32 (by omega)]; exact hL.pay i (by omega) hi2

omit [XHost] in
theorem PayWs.toLoop_even {us L : List (BitVec 32)} {c0 p : Nat} {hs : List (BitVec 32)}
    (hL : PayWs us c0 p hs (2 * (hs.length / 2)) L) (he : hs.length % 2 = 0) : LoopWs us c0 p hs hs.length L :=
  ⟨hL.len, hL.old, hL.pad, hL.w1, fun j hj => hL.pay j (by omega) hj, fun h => absurd h (by omega)⟩

omit [XHost] in
/-- An odd `k`: the last handle zero-extended at `p + 4 + 2 (k / 2)`. -/
theorem PayWs.toLoop_odd {us L : List (BitVec 32)} {c0 p : Nat} {hs : List (BitVec 32)}
    (hL : PayWs us c0 p hs (2 * (hs.length / 2)) L) (ho : hs.length % 2 = 1) (hp : c0 ≤ p)
    (hc : p + 4 + 2 * (hs.length / 2) + 1 < L.length) :
    LoopWs us c0 p hs hs.length
      ((L.set (p + 4 + 2 * (hs.length / 2)) ((BitVec.setWidth 64 (hs.getD (2 * (hs.length / 2)) 0#32)).extractLsb' 0 32)).set
        (p + 4 + 2 * (hs.length / 2) + 1) ((BitVec.setWidth 64 (hs.getD (2 * (hs.length / 2)) 0#32)).extractLsb' 32 32)) := by
  refine ⟨by simp only [List.length_set]; exact hL.len, fun i hi => ?_, fun hlt => ?_, ?_, fun i hi => ?_, fun _ => ?_⟩
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]; exact hL.old i hi
  · rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]; exact hL.pad hlt
  · rw [u64At_set_ne32 (by omega) (by omega), u64At_set_ne32 (by omega) (by omega)]; exact hL.w1
  · rw [getD_set_ne32 (by omega)]
    by_cases h0 : i = 2 * (hs.length / 2)
    · subst h0
      rw [getD_set_self32 (by omega), sw64_lo]
    · rw [getD_set_ne32 (by omega)]; exact hL.pay i (by omega) hi
  · rw [show p + 4 + hs.length = p + 4 + 2 * (hs.length / 2) + 1 by omega,
      getD_set_self32 (by simp only [List.length_set]; omega), sw64_hi]

namespace Miss

/-! ## The model at the header block -/

theorem miss_model {x : Args} {L : List (BitVec 32)} {d : Nat} {w : BitVec 64}
    (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) (hp : PayloadOK2 x.st x.img.us)
    (hdec : ∀ h ∈ x.hs, (x.st.decodeL h.toNat).isSome) (hn32 : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.limit)
    (hL : LoopWs x.img.us x.img.top (pl x) x.hs x.hs.length L)
    (hw : w.toNat = 1045 + 512 * (if lpOf x.st x.hs then 1 else 0))
    (hz : x.g.slot (slotAt x d) = 0#64)
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hlim : x.g.count < x.g.limit) :
    ∃ st', x.st.internLsC2 (x.hs.map (·.toNat)) = some (pl x, st') ∧
      StoreImgOK2 st' (varImg2 (withWs x.img ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1)
        (w.extractLsb' 32 32)) (pl x)) x.v (BitVec.ofNat 32 (hash32 x.v))) ∧
      GenOKx st' (x.g.put (slotAt x d) (slotWord x.v (pl x))) ∧
      PayloadOK2 st' (varImg2 (withWs x.img ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1)
        (w.extractLsb' 32 32)) (pl x)) x.v (BitVec.ofNat 32 (hash32 x.v))).us ∧
      Grow2 x.img (varImg2 (withWs x.img ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1)
        (w.extractLsb' 32 32)) (pl x)) x.v (BitVec.ofNat 32 (hash32 x.v))) ∧
      Pad02 x.img (varImg2 (withWs x.img ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1)
        (w.extractLsb' 32 32)) (pl x)) x.v (BitVec.ofNat 32 (hash32 x.v))) (placeU x.img.top x.v) := by
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hLl := hL.len
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hp1 : pl x + 1 < L.length := by omega
  have hlc : ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)).length =
      x.img.us.length := by
    simp only [List.length_set]; exact hLl
  have holdc : ∀ j, j < x.img.top →
      ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)).getD j 0#32 =
        x.img.us.getD j 0#32 := fun j hj => by
    rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]; exact hL.old j hj
  have hc : placeU x.st.top x.v ≤ x.st.cap := by
    show x.st.top + x.st.top % 2 ≤ x.st.cap
    rw [← hok.top, ← hok.limit]; omega
  have hokc : StoreImgOK2 (stP x)
      (withWs x.img ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)) (pl x)) :=
    GenChunkMk.StoreImgOK2.pad _ hok _ hlc holdc hc (fun hp => by
      have hp' : x.img.top < pl x := hp
      refine ⟨?_, by omega⟩
      show ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)).getD x.img.top 0#32 = 0#32
      rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]
      exact hL.pad hp')
  have hgc : GenOKx (stP x) x.g := GenChunkMk.GenOKx.padTop2 hg _
  have hpc : PayloadOK2 (stP x) ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)) :=
    GenChunkMk.PayloadOK2.padTop2
      (GenChunkMk.PayloadOK2.of_agree hok.wf2 hp (fun j hj => holdc j (by rw [hok.top]; exact hj))) _
  have hkids : (stP x).KidsOK x.v := Store.KidsOK_padTop2 (by
    intro u hu
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hu
    exact hdec h hh)
  have hfit : x.v.fits = true := by
    show decide ((x.hs.map (·.toNat)).length < 2 ^ 32) = true
    rw [List.length_map]; exact decide_eq_true hn32
  have hcand : GenVar.CandOK (stP x) ((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32))
      (pl x) x.v := cand_ok hL hp1 (lpOf x.st x.hs) hw rfl
  have hwfc : (stP x).WF := hokc.wf
  have habs : ∀ h, (stP x).node? h ≠ some x.v :=
    hgc.absent hwfc (ConLecheX86.Prove.Store.GenVar.var_inGen rfl) rfl hz (fun e he => (hprev e he).2)
  have htopP : (stP x).top = pl x := hokc.top.symm
  have hun : x.v.units = 2 * (2 + (x.hs.length + 1) / 2) := by
    show 2 * (2 + ((x.hs.map (·.toNat)).length + 1) / 2) = _
    rw [List.length_map]
  have hcapP : (stP x).cap = x.img.limit := hokc.limit.symm
  have hroom' : (stP x).top + x.v.units ≤ (stP x).cap := by
    rw [htopP, hun, hcapP]; exact hroom
  obtain ⟨st', hint, hok', hg', hp'⟩ := ConLecheX86.F2.Prove.Store.GenVar.StoreImgOK2.miss_var hokc hgc hpc rfl
    hkids hfit hcand (by show (x.img.top + x.img.top % 2) % 2 = 0; omega) habs hroom'
    (BitVec.ofNat 32 (hash32 x.v)) hz (fun e he => (hprev e he).1) hlim
  have hidx : x.st.index[x.v]? = none := by
    cases hx : x.st.index[x.v]? with
    | none => rfl
    | some g0 =>
      exfalso
      exact habs g0 ((hwfc.index x.v g0).mp (by rw [Store.padTop2_index]; exact hx))
  rw [htopP] at hint hg'
  refine ⟨st', ?_, hok', hg', hp', ⟨?_, fun j hj => ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, fun hlt => ?_⟩
  · rw [internLsC2_eq hok hn32 hroom, ← Store.internP2_miss hidx]
    exact hint
  · show (((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)).set (pl x + 1)
      (BitVec.ofNat 32 (hash32 x.v))).length = x.img.us.length
    simp only [List.length_set]; exact hLl
  · show (((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)).set (pl x + 1)
      (BitVec.ofNat 32 (hash32 x.v))).getD j 0#32 = x.img.us.getD j 0#32
    rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega)]
    exact hL.old j hj
  · show x.img.top ≤ pl x + x.v.units
    omega
  · show (((L.set (pl x) (w.extractLsb' 0 32)).set (pl x + 1) (w.extractLsb' 32 32)).set (pl x + 1)
      (BitVec.ofNat 32 (hash32 x.v))).getD x.img.top 0#32 = 0#32
    have hlt' : x.img.top < pl x := hlt
    rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega), getD_set_ne32 (by omega)]
    exact hL.pad hlt'

/-! ## The regions -/

/-- An end at `cl_exhausted` with one more cell in front of the frame (the top word written before the count test). -/
theorem mk_exh3 {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A B C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (B ∗ (C ∗ R))) :
    mkLListCR.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  mk_exh (A := A ∗ B) (C := C) hsp h14 h15 hdf hkept (by rw [SepProp.sepConj_assoc]; exact hm)

end Miss

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
    hr8, hr10, hrax, hd, hprev⟩, hz⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc'
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hnp : np x = x.hs.length / 2 := rfl
  have hplace := GenChunkMk.place_code (top := x.img.top) (by omega)
  have hP : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := by
    rw [BitVec.toNat_ofNat]; omega
  have hq : (BitVec.ofNat 64 x.img.top + 1#64 &&& 18446744073709551614#64).toNat = x.img.top + x.img.top % 2 := by
    rw [hplace, hP]
  have hlen0 := padL_len x d
  have hoff1 := off_w1 (B := s.regs.r15.toBitVec) (p := x.img.top + x.img.top % 2) (by omega)
  have hw18 : WrOK (s.regs.r15.toBitVec + (BitVec.ofNat 64 x.img.top + 1#64 &&& 18446744073709551614#64) * 4#64 +
      8#64) 8 := by
    rw [hplace]; exact hwP.2.off (by have := hok.floor; rw [hoff1]; first | omega | (unfold pl; omega)) (by rw [hoff1]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hoff1r : (s.regs.r15.toBitVec + (BitVec.ofNat 64 x.img.top + 1#64 &&& 18446744073709551614#64) * 4#64 +
      8#64 - s.regs.r15.toBitVec).toNat = 4 * (x.img.top + x.img.top % 2 + 2) := by
    rw [hplace]; exact hoff1
  have hn := ConLecheX86.Prove.Store.GenVar.n_le x.g hg.lg_le
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hdi, ← hsp]
  xrunH hk
  ·
    xend; exact mk_exh3 hsp h14 h15 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    have hlim : x.g.count < x.g.limit := by
      have hl := hg.limit_lt
      have hcl := hg.limit
      rw [ConLecheX86.Prove.Store.ult_ofNat_iff (by omega) (by omega)] at hcnt
      simpa using hcnt
    have hz1 : s.regs.rsi.toBitVec >>> 1 = 0#64 := by assumption
    have hr8n : (s.regs.rsi.toBitVec >>> 1).toNat = np x := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsi]
    have hnp0 : np x = 0 := by rw [← hr8n, hz1]; rfl
    xcut (.modd (((padL x d).set (x.img.top + x.img.top % 2 + 2)
      (s.regs.rsi.toBitVec.extractLsb' 0 32)).set (x.img.top + x.img.top % 2 + 2 + 1)
        (s.regs.rsi.toBitVec.extractLsb' 32 32)))
    · refine ⟨⟨d, ⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
        hr8, hr10, hrax, hd, hz, hprev, hlim, ?_⟩, ?_, ?_⟩
      · rw [hplace, h15]
      · show (0#64 : BitVec 64).toNat = np x
        rw [hnp0]; rfl
      · rw [hnp0]
        exact PayWs.init hsi (by omega) (by omega) (by omega)
    · simp only [hplace, hP] at hm
      rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, pl, StoreCells2, HotCellsApp2, HotCells, GenCells, gcnt_n,
        ConLecheX86.Prove.Store.ofNat_add_ofNat] at hm ⊢
      xsep hm
    all_goals omega
  ·
    have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    have hlim : x.g.count < x.g.limit := by
      have hl := hg.limit_lt
      have hcl := hg.limit
      rw [ConLecheX86.Prove.Store.ult_ofNat_iff (by omega) (by omega)] at hcnt
      simpa using hcnt
    have hnz1 : (s.regs.rsi.toBitVec >>> 1 == 0#64) = false := by assumption
    have hr8n : (s.regs.rsi.toBitVec >>> 1).toNat = np x := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsi]
    have hnp0 : 0 < np x := by
      rcases Nat.eq_zero_or_pos (np x) with h | h
      · have e : s.regs.rsi.toBitVec >>> 1 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr8n, h]; rfl)
        rw [e] at hnz1; exact absurd hnz1 (by decide)
      · exact h
    xcut (.mcp 0 (((padL x d).set (x.img.top + x.img.top % 2 + 2)
      (s.regs.rsi.toBitVec.extractLsb' 0 32)).set (x.img.top + x.img.top % 2 + 2 + 1)
        (s.regs.rsi.toBitVec.extractLsb' 32 32)))
    · refine ⟨⟨d, ⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
        hr8, hr10, hrax, hd, hz, hprev, hlim, ?_⟩, ?_, hnp0, hr8n, ?_⟩
      · rw [hplace, h15]
      · first | trivial | rfl
      · exact PayWs.init hsi (by omega) (by omega) (by omega)
    · simp only [hplace, hP] at hm
      rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, pl, StoreCells2, HotCellsApp2, HotCells, GenCells, gcnt_n,
        ConLecheX86.Prove.Store.ofNat_add_ofNat] at hm ⊢
      xsep hm
    all_goals omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_mcp {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.mcp j L) := by
  xenter hk
  obtain ⟨⟨d, hmb⟩, hrcx, hj, hr9, hL⟩ := hpre
  have hmb0 := hmb
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
    hr8, hr10, hrax, hd, hz, hprev, hlim, hr11⟩ := hmb0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc'
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hLl : L.length = x.img.us.length := hL.len
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hnp : np x = x.hs.length / 2 := rfl
  have hr11' : s.regs.r11.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (pl x) * 4#64 := by
    rw [h15]; exact hr11
  have hoff : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat =
      4 * (pl x + 4 + 2 * j) := off_ix8 hr11' hrcx (by omega)
  have hidx : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4 =
      pl x + 4 + 2 * j := by rw [hoff]; omega
  have hw8 : WrOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 :=
    hwP.2.off (by have := hok.floor; rw [hoff]; first | omega | (unfold pl; omega)) (by rw [hoff]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hb : 2 * s.regs.rcx.toBitVec.toNat + 1 < x.hs.length := by rw [hrcx]; omega
  have hrd' : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd
  simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hdi, ← hsp]
  rw [w32RO_pair s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb, ← ix8_addr]
  xrun hk
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r9.toBitVec = true := by assumption
    rw [ult_succ hrcx hr9 (by omega)] at hlt
    have hlt' : j + 1 < np x := of_decide_eq_true hlt
    xcut (.mcp (j + 1) ((L.set (pl x + 4 + 2 * j) ((u64At x.hs (2 * j)).extractLsb' 0 32)).set (pl x + 4 + 2 * j + 1)
      ((u64At x.hs (2 * j)).extractLsb' 32 32)))
    · exact ⟨⟨d, hmb⟩, rax_succ hrcx (by omega), hlt', hr9, hL.step2 (by omega) (by omega)⟩
    · rw [hidx, hrcx] at hm
      rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb, ← ix8_addr, hrcx, add44]
      xsep hm
    all_goals omega
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r9.toBitVec = false := by assumption
    rw [ult_succ hrcx hr9 (by omega)] at hlt
    have hlt' : j + 1 = np x := by have := of_decide_eq_false hlt; omega
    xcut (.modd ((L.set (pl x + 4 + 2 * j) ((u64At x.hs (2 * j)).extractLsb' 0 32)).set (pl x + 4 + 2 * j + 1)
      ((u64At x.hs (2 * j)).extractLsb' 32 32)))
    · refine ⟨⟨d, hmb⟩, ?_, ?_⟩
      · rw [← hlt']; exact rax_succ hrcx (by omega)
      · have h := hL.step2 (by omega) (by omega)
        rw [hlt'] at h
        exact h
    · rw [hidx, hrcx] at hm
      rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb, ← ix8_addr, hrcx, add44]
      xsep hm
    all_goals omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_modd {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.modd L) := by
  xenter hk
  obtain ⟨⟨d, hmb⟩, hrcx, hL⟩ := hpre
  have hmb0 := hmb
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
    hr8, hr10, hrax, hd, hz, hprev, hlim, hr11⟩ := hmb0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc'
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hLl : L.length = x.img.us.length := hL.len
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hnp : np x = x.hs.length / 2 := rfl
  have hr11' : s.regs.r11.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (pl x) * 4#64 := by
    rw [h15]; exact hr11
  have hoff : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat =
      4 * (pl x + 4 + 2 * np x) := off_ix8 hr11' hrcx (by omega)
  have hidx : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4 =
      pl x + 4 + 2 * np x := by rw [hoff]; omega
  have hrd' : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd
  simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hdi, ← hsp]
  xrunH hk
  ·
    have he : s.regs.rsi.toBitVec &&& 1#64 = 0#64 := by assumption
    have heven := and1_even hsi he
    xcut (.mflags L)
    · exact ⟨⟨d, hmb⟩, hL.toLoop_even heven⟩
    · rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals omega
  ·
    have hne : (s.regs.rsi.toBitVec &&& 1#64 == 0#64) = false := by assumption
    have hodd : x.hs.length % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one x.hs.length with h | h
      · have e := and1_zero hsi h
        rw [e] at hne; exact absurd hne (by decide)
      · exact h
    have hb : 2 * s.regs.rcx.toBitVec.toNat < x.hs.length := by rw [hrcx]; omega
    have hw8 : WrOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 :=
      hwP.2.off (by have := hok.floor; rw [hoff]; first | omega | (unfold pl; omega)) (by rw [hoff]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
    rw [w32RO_at s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb, ← ix8_addr]
    xrun hk
    xcut (.mflags ((L.set (pl x + 4 + 2 * np x)
      ((BitVec.setWidth 64 (x.hs.getD (2 * np x) 0#32)).extractLsb' 0 32)).set (pl x + 4 + 2 * np x + 1)
        ((BitVec.setWidth 64 (x.hs.getD (2 * np x) 0#32)).extractLsb' 32 32)))
    · exact ⟨⟨d, hmb⟩, hL.toLoop_odd hodd (by omega) (by omega)⟩
    · rw [hidx, hrcx] at hm
      rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [w32RO_at t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb, ← ix8_addr, hrcx]
      xsep hm
    all_goals omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_mflags {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.mflags L) := by
  xenter hk
  obtain ⟨⟨d, hmb⟩, hL⟩ := hpre
  have hmb0 := hmb
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
    hr8, hr10, hrax, hd, hz, hprev, hlim, hr11⟩ := hmb0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hdi, ← hsp]
  xrunH hk
  ·
    have hz0 : s.regs.rsi.toBitVec = 0#64 := by assumption
    have hn0 : x.hs.length = 0 := by rw [← hsi, hz0]; rfl
    have hnil : x.hs = [] := List.eq_nil_of_length_eq_zero hn0
    xcut (.mhdr L)
    · refine ⟨⟨d, hmb⟩, hL, ?_⟩
      rw [hnil]; rfl
    · rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals omega
  ·
    have hnz : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
    have hn0 : 0 < x.hs.length := by
      rcases Nat.eq_zero_or_pos x.hs.length with h | h
      · have e : s.regs.rsi.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsi, h]; rfl)
        rw [e] at hnz; exact absurd hnz (by decide)
      · exact h
    xcut (.mor 0 L)
    · refine ⟨⟨d, hmb⟩, hL, ?_, hn0, ?_⟩
      · first | trivial | rfl
      · first | trivial | rfl
    · rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    all_goals omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_mor {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (i : Nat) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.mor i L) := by
  xenter hk
  obtain ⟨⟨d, hmb⟩, hL, hrcx, hi, hrdx⟩ := hpre
  have hmb0 := hmb
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
    hr8, hr10, hrax, hd, hz, hprev, hlim, hr11⟩ := hmb0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc'
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  have hLl : L.length = x.img.us.length := hL.len
  obtain ⟨hlive, hhtop⟩ := kid_top hok hdec hi
  have hJ : (BitVec.setWidth 64 (x.hs.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat = (x.hs.getD i 0#32).toNat := by
    rw [hrcx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.hs.getD i 0#32).isLt; omega)]
  have hJl : (BitVec.setWidth 64 (x.hs.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat < L.length := by
    rw [hJ]; omega
  have hb : s.regs.rcx.toBitVec.toNat < x.hs.length := by rw [hrcx]; exact hi
  have hrd' : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd
  simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hdi, ← hsp]
  rw [ConLecheX86.Prove.F9.words32RO_splitB s.regs.rdi.toBitVec s.regs.rcx.toBitVec x.hs hb]
  xrun hk
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rsi.toBitVec = true := by assumption
    rw [ult_succ hrcx hsi (by omega)] at hlt
    have hlt' : i + 1 < x.hs.length := of_decide_eq_true hlt
    xcut (.mor (i + 1) L)
    · exact ⟨⟨d, hmb⟩, hL, rax_succ hrcx (by omega), hlt', r9_step hok hi hL.old hlive hhtop hrdx hJ⟩
    · rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [ConLecheX86.Prove.F9.words32RO_splitB t.regs.rdi.toBitVec s.regs.rcx.toBitVec x.hs hb]
      xsep hm
    all_goals omega
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rsi.toBitVec = false := by assumption
    rw [ult_succ hrcx hsi (by omega)] at hlt
    have hlt' : i + 1 = x.hs.length := by have := of_decide_eq_false hlt; omega
    have h9 := r9_step hok hi hL.old hlive hhtop hrdx hJ
    rw [hlt', List.take_length] at h9
    xcut (.mhdr L)
    · exact ⟨⟨d, hmb⟩, hL, h9⟩
    · rw [hsp, h14, h15, hdi] at hm
      simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      rw [ConLecheX86.Prove.F9.words32RO_splitB t.regs.rdi.toBitVec s.regs.rcx.toBitVec x.hs hb]
      xsep hm
    all_goals omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_mhdr {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (L : List (BitVec 32)) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.mhdr L) := by
  xenter hk
  obtain ⟨⟨d, hmb⟩, hL, hrdx⟩ := hpre
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩,
    hr8, hr10, hrax, hd, hz, hprev, hlim, hr11⟩ := hmb
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc'
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hLl : L.length = x.img.us.length := hL.len
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hr11' : s.regs.r11.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (pl x) * 4#64 := by
    rw [h15]; exact hr11
  have hoff0 : (s.regs.r11.toBitVec - s.regs.r15.toBitVec).toNat = 4 * pl x := off_p0 hr11' (by omega)
  have hoff4 : (s.regs.r11.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat = 4 * (pl x + 1) := off_p4 hr11' (by omega)
  have hix0 : (s.regs.r11.toBitVec - s.regs.r15.toBitVec).toNat / 4 = pl x := by rw [hoff0]; omega
  have hix4 : (s.regs.r11.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat / 4 = pl x + 1 := by rw [hoff4]; omega
  have hw0 : WrOK s.regs.r11.toBitVec 4 := hwP.2.off (by have := hok.floor; rw [hoff0]; first | omega | (unfold pl; omega)) (by rw [hoff0]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hw4 : WrOK (s.regs.r11.toBitVec + 4#64) 4 := hwP.2.off (by have := hok.floor; rw [hoff4]; first | omega | (unfold pl; omega)) (by rw [hoff4]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hn := ConLecheX86.Prove.Store.GenVar.n_le x.g hg.lg_le
  have hi : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  have hP32 : pl x < 2 ^ 32 := by omega
  simp only [MMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hdi, ← hsp, ← hr8]
  xrunH hk
  xend
  have hw : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 512#32 ||| 1045#32)).toNat =
      1045 + 512 * (if lpOf x.st x.hs then 1 else 0) := by
    rw [MakerTail.or512_toNat _ (by decide) (by decide), MakerTail.bit9_setWidth, hrdx]
  obtain ⟨st', hint, hok', hg', hp', hgrow, hpad⟩ := miss_model hok hg hp hdec hn32 hroom hL hw hz hprev hlim
  have hraxm : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (pl x)))).toNat = pl x := by
    rw [ConLecheX86.Prove.Store.GenVar.rax32V (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  refine mk_ret st' _ _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
    ⟨?_, hok', hg', hp', hgrow, rfl, rfl, hpad⟩ ?_
  · rw [hint, hraxm]
  · show m ⊨ _
    rw [hix0, hix4, hi, hr10, ConLecheX86.Prove.Store.GenVar.setWidth32_ofNatV (hash32_lt _),
      ConLecheX86.Prove.Store.GenVar.slot_orV hP32, top_new hsi hn32, hsp, h14, h15, hdi, hr8] at hm
    have hun : x.v.units = 2 * (2 + (x.hs.length + 1) / 2) := by
      show 2 * (2 + ((x.hs.map (·.toNat)).length + 1) / 2) = _
      rw [List.length_map]
    simp only [StoreCells2, HotCellsApp2, HotCells, GenCells, varImg2, hun, List.set_set, sw64_lo,
      ConLecheX86.Prove.Store.GenVar.gput_baseV, ConLecheX86.Prove.Store.GenVar.gput_lgV,
      ConLecheX86.Prove.Store.GenVar.gput_countV, ConLecheX86.Prove.Store.GenVar.gput_limitV,
      put_flgL, ConLecheX86.Prove.Store.GenVar.gput_slotsV, GenImg.put_n, gcnt_n] at hm ⊢
    xsep hm

end ConLecheX86.F2.Prove.Store.MkLListIn
