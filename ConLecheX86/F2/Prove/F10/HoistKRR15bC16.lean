import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistPUC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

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
/-! ## Frame words -/

omit [XHost] in
private theorem x15b_getD_set_neK (l : List (BitVec 64)) {i j : Nat} (v : BitVec 64) (h : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
private theorem x15b_gsK (l : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) :
    (l.set i v).getD j d = if i = j ∧ j < l.length then v else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

/-- Frame words that agree but at ROOM (17), WCNT (22) and the root state (24-29). -/
private def x15b_AgK (fw fw' : List (BitVec 64)) : Prop :=
  fw'.length = fw.length ∧ ∀ j, j ≠ 17 → j ≠ 22 → (j < 24 ∨ 29 < j) → fw'.getD j 0 = fw.getD j 0

omit [XHost] in
private theorem x15b_Ag_reflK (fw : List (BitVec 64)) : x15b_AgK fw fw := ⟨rfl, fun _ _ _ _ => rfl⟩

omit [XHost] in
private theorem x15b_Ag_setK {fw fw' : List (BitVec 64)} (h : x15b_AgK fw fw') {i : Nat} (v : BitVec 64)
    (hi : i = 17 ∨ i = 22 ∨ (24 ≤ i ∧ i ≤ 29)) : x15b_AgK fw (fw'.set i v) :=
  ⟨by rw [List.length_set, h.1], fun j h1 h2 h3 => by
    rw [x15b_getD_set_neK _ _ (by omega)]; exact h.2 j h1 h2 h3⟩

private theorem x15b_fixCK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (ha : x15b_AgK fw fw') : FixC x g fw' := by
  obtain ⟨hl, hj⟩ := ha
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, ⟨l1, l2, l3⟩, f5, f10, f11, f12, f13, f14, f15, f16, f78⟩ := h
  refine ⟨⟨by rw [hl, h0], ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hj _ (by omega) (by omega) (by omega)]; assumption)

private theorem x15b_h2tK {x : HArgs hoistV} {g : Geo} {im : FImg} {fw' : List (BitVec 64)} (h : H2T x g im)
    (ha : x15b_AgK im.fw fw') {sk' : List (BitVec 32)} : H2T x g { im with fw := fw', sk := sk' } := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨⟨cnt, hc, hcl, hix, hnz⟩, hfp, ⟨hol, ho18, hos⟩⟩ := h
  refine ⟨⟨cnt, ?_, hcl, hix, hnz⟩, ?_, ⟨hol, ?_, ?_⟩⟩
  · show fw'.getD 8 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact hc
  · intro j hj15
    show fw'.getD (33 + j) 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact hfp j hj15
  · show fw'.getD 18 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact ho18
  · intro j hjl
    obtain ⟨a, b⟩ := hos j hjl
    have : j < 15 := by omega
    exact ⟨by rw [hj _ (by omega) (by omega) (by omega)]; exact a,
      by rw [hj _ (by omega) (by omega) (by omega)]; exact b⟩

private theorem x15b_opAtK {x : HArgs hoistV} {im : FImg} {og : OpG} {fw' : List (BitVec 64)} (h : OpAt x im og)
    (ha : x15b_AgK im.fw fw') {sk' : List (BitVec 32)} : OpAt x { im with fw := fw', sk := sk' } og := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, ?_, h4⟩
  · show fw'.getD 30 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact h2
  · show fw'.getD 31 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact h3

private theorem x15b_tgAtK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob : Nat}
    {fw' : List (BitVec 64)} (h : TgAt x im tg ob) (ha : x15b_AgK im.fw fw') {sk' : List (BitVec 32)} :
    TgAt x { im with fw := fw', sk := sk' } tg ob := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨h1, h2, ⟨has, hh, hb⟩, h4⟩ := h
  refine ⟨h1, h2, ⟨has, ?_, hb⟩, ?_⟩
  · show fw'.getD 20 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact hh
  · show fw'.getD 19 0 = _
    rw [hj _ (by omega) (by omega) (by omega)]; exact h4

private theorem x15b_R0_leK (x : HArgs hoistV) (g : Geo) : R0Of x g ≤ 2 ^ 32 := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  unfold R0Of r10Of; omega

/-- The walk cut after the push of a root on the empty walk stack. -/
private theorem x15b_wk_pushK {x : HArgs hoistV} {g : Geo} {im : FImg} {og : OpG} {w : WalkG} {s s' : MachineData}
    {fw' : List (BitVec 64)} {v : Nat} {rest' : List Handle}
    (hw : WkAt x g im og w s) (hws : w.ws = []) (ha : x15b_AgK im.fw fw')
    (hroom : (dsCur x og w).length < R0Of x g) (hv : v < 2 ^ 32)
    (hrs : RootSt x fw' w.k rest')
    (h22 : fw'.getD 22 0 = BitVec.ofNat 64 1)
    (h17 : fw'.getD 17 0 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - 1))
    (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13.toBitVec = aS x g + BitVec.ofNat 64 (4 * (R0Of x g - 1)))
    (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp) :
    WkAt x g { im with fw := fw', sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 v) } og
      { w with ws := [v], rest := rest' } s' := by
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, -, -, hr12, -, hvis, h23, hvc, -, hrbx, hrbp,
    hcs⟩ := hw
  rw [hws] at hstk
  have hstk' := stk_pushW (v := v) hstk (by simp only [List.length_nil]; omega) hv
  simp only [List.length_nil, Nat.sub_zero] at hstk'
  refine ⟨x15b_opAtK hop ha, hgi, x15b_tgAtK htg ha, hkM, hik, htgk, hds0, hdg, hstk', ?_, h22, h17, ?_, h13, hvis,
    ?_, hvc, hrs, ?_, ?_, hcs⟩
  · show fw'.getD 21 0 = _
    rw [ha.2 _ (by omega) (by omega) (by omega)]; exact h21
  · rw [h12]; exact hr12
  · show fw'.getD 23 0 = _
    rw [ha.2 _ (by omega) (by omega) (by omega)]; exact h23
  · rw [hbx]; exact hrbx
  · rw [hbp]; exact hrbp

/-! ## ORDER, the DFS stack, the DFS goal -/

private theorem x15b_ol_ltK {x : HArgs hoistV} (hml : x.o.m ≤ x.o.cells.length)
    (hc : ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size) : ∀ c ∈ olOf x, c < x.all.size := by
  intro c hc'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  rw [List.length_take] at hj
  have := hc j (by omega)
  rw [List.getElem_take]
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

private theorem x15b_xs_sizeK {x : HArgs hoistV} (hml : x.o.m ≤ x.o.cells.length)
    (hc : ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size) : (xsOf x).size = x.o.m := by
  rw [ofOrder_size _ _ (x15b_ol_ltK hml hc)]
  simp only [olOf, List.length_map, List.length_take]
  omega

private theorem x15b_dsCur_memK {x : HArgs hoistV} {og : OpG} {w : WalkG}
    (hds0 : ∀ m ∈ w.ds0, opI x og.o < m ∧ m < x.o.m) (hsz : (xsOf x).size = x.o.m) :
    ∀ m ∈ dsCur x og w, opI x og.o < m ∧ m < x.o.m := by
  intro m hm
  unfold dsCur at hm
  rw [pushAll_eq, Array.toList_append, List.mem_append] at hm
  rcases hm with hm | hm
  · exact hds0 m (by simpa using hm)
  · rw [List.toList_toArray] at hm
    obtain ⟨om, hom, hb⟩ := List.mem_filterMap.1 hm
    rw [Array.toList_map, List.mem_map] at hom
    obtain ⟨n, -, rfl⟩ := hom
    cases hn : (idxH (xsOf x))[n]? with
    | none => rw [hn] at hb; cases hb
    | some m' =>
      rw [hn] at hb
      simp only [Option.bind_some] at hb
      split at hb
      · rename_i hcnd
        cases hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcnd
        refine ⟨hcnd.1, ?_⟩
        rw [idx_get] at hn
        have := (ixF_le hn).2 rfl
        omega
      · cases hb

private theorem x15b_dfsGoalK {x : HArgs hoistV} {og : OpG} {w : WalkG}
    (hdg : DfsGoal x og (og.tg.insert w.k (opI x og.o))
      (pushAll (opI x og.o) w.k w.ds0.toArray (edgeFH x.st (xsOf x) w.k)))
    (hu : usedH x.st (xsOf x)[w.k]! = w.acc) :
    DfsGoal x { og with tg := og.tg.insert w.k (opI x og.o) } (og.tg.insert w.k (opI x og.o))
      (dsCur x og w).toArray := by
  have e : edgeFH x.st (xsOf x) w.k = w.acc.map ((idxH (xsOf x))[·]?) := by
    show (usedH x.st (xsOf x)[w.k]!).map _ = _
    rw [hu]
  rw [e] at hdg
  exact hdg

/-! ## The exits to `dfs` (no root left) -/

/-- The dfs cut's facts when the expansion of `k` is done: no root left, the walk stack empty. -/
private theorem x15b_dfs_preK {x : HArgs hoistV} {g : Geo} {im : FImg} {og : OpG} {w : WalkG}
    {t s s' : MachineData}
    (hb : Base x g im t s') (hh2 : H2T x g im) (hwk : WkAt x g im og w s) (hws : w.ws = [])
    (hweq : WalkEq x w.k w.seen w.acc []) (hbx : s'.regs.rbx = s.regs.rbx) (h12 : s'.regs.r12 = s.regs.r12) :
    Base x g im t s' ∧ H2T x g im ∧ OpAt x im { og with tg := og.tg.insert w.k (opI x og.o) } ∧ 1 ≤ og.gi ∧
      TgAt x im (og.tg.insert w.k (opI x og.o)) (og.o + 1) ∧
      VISPre g.vlg im.vs (genOf x.o.m (og.tg.insert w.k (opI x og.o))) ∧ im.cs = x.o.cells ∧
      s'.regs.rbx.toBitVec = BitVec.ofNat 64 (opI x og.o) ∧ StkOK (R0Of x g) im.sk (dsCur x og w) [] ∧
      im.fw.getD 21 0 = BitVec.ofNat 64 (dsCur x og w).length ∧ im.fw.getD 22 0 = 0 ∧
      im.fw.getD 17 0 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length) ∧
      s'.regs.r12.toBitVec = aS x g + BitVec.ofNat 64 (4 * (dsCur x og w).length) ∧
      (∀ m ∈ dsCur x og w, opI x og.o < m ∧ m < x.o.m) ∧
      DfsGoal x { og with tg := og.tg.insert w.k (opI x og.o) } (og.tg.insert w.k (opI x og.o))
        (dsCur x og w).toArray := by
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, hr12, hr13, hvis, h23, hvc, hrs,
    hrbx, hrbp, hcs⟩ := hwk
  have hargs := hb.1.2.2.2.2.2.2.2.1
  rw [hws] at hstk h22 h17
  refine ⟨hb, hh2, hop, hgi, htg, hvis.toPre, hcs, by rw [hbx]; exact hrbx, hstk, h21, by rw [h22]; rfl,
    by rw [h17]; rfl, by rw [h12]; exact hr12,
    x15b_dsCur_memK hds0 (x15b_xs_sizeK hargs.2.2.2.1 hargs.2.2.2.2), x15b_dfsGoalK hdg hweq.1⟩

/-- The dfs cut's measure is below the root cut's. -/
private theorem x15b_dfs_measK {x : HArgs hoistV} {g : Geo} {og : OpG} {w : WalkG} (hkM : w.k < x.o.m)
    (htgk : og.tg[w.k]? = none) :
    dfsB { og with tg := og.tg.insert w.k (opI x og.o) } +
        (x.o.m - genOf x.o.m (og.tg.insert w.k (opI x og.o))) * 2 ^ 300 + (dsCur x og w).length <
      dfsB og + (x.o.m - (genOf x.o.m og.tg + 1)) * 2 ^ 300 + (dsCur x og w).length + walkM g w 0 + 1 := by
  rw [genOf_insert hkM htgk]
  have e : dfsB { og with tg := og.tg.insert w.k (opI x og.o) } = dfsB og := rfl
  rw [e]
  omega

/-! ## The exits to `wl` (a root pushed) -/

omit [XHost] in
private theorem x15b_walkM_pushK (g : Geo) (w w' : WalkG) (hv : w'.vcnt = w.vcnt) (hws : w.ws = [])
    (hws' : w'.ws.length = 1) (hl : w.rest.length = w'.rest.length + 1) :
    walkM g w' 0 + 2 ^ 98 < walkM g w 0 + 1 := by
  unfold walkM
  rw [hv, hws, hws', hl, List.length_nil]
  have e : (2 * (w'.rest.length + 1) + 0 + 0) * 2 ^ 100 = (2 * w'.rest.length + 1 + 0) * 2 ^ 100 + 2 ^ 100 := by
    rw [show 2 * (w'.rest.length + 1) + 0 + 0 = (2 * w'.rest.length + 1 + 0) + 1 by omega, Nat.add_mul,
      Nat.one_mul]
  have h98 : (2 : Nat) ^ 98 < 2 ^ 100 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private theorem x15b_wl_measK {x : HArgs hoistV} {g : Geo} {og : OpG} {w : WalkG} (v : Handle) (rest' : List Handle)
    (hws : w.ws = []) (hr : w.rest = v :: rest') :
    dfsB og + (x.o.m - (genOf x.o.m og.tg + 1)) * 2 ^ 300 + (dsCur x og { w with ws := [v], rest := rest' }).length +
        walkM g { w with ws := [v], rest := rest' } 0 + 2 ^ 98 <
      dfsB og + (x.o.m - (genOf x.o.m og.tg + 1)) * 2 ^ 300 + (dsCur x og w).length + walkM g w 0 + 1 := by
  have hW := x15b_walkM_pushK g w { w with ws := [v], rest := rest' } rfl hws rfl
    (by rw [hr]; rfl)
  have hd : (dsCur x og { w with ws := [v], rest := rest' }).length = (dsCur x og w).length := rfl
  rw [hd]
  omega

/-! ## Handles and words -/

/-- A handle that decodes is below `2^32`. -/
private theorem x15b_h32K {x : HArgs hoistV} (hok : StoreImgOK2 x.st x.img) {e : Handle}
    (hd : (x.st.decodeE e).isSome) : e < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := dec_view hd
  exact (arena_node hok hv).2.2.2.1

omit [XHost] in
private theorem x15b_sw32K (w : BitVec 64) : BitVec.setWidth 32 w = BitVec.ofNat 32 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

omit [XHost] in
private theorem x15b_ofNat32_modK (n : Nat) : BitVec.ofNat 32 (n % 2 ^ 32) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

omit [XHost] in
private theorem x15b_hi32K (w : BitVec 64) : BitVec.setWidth 32 (w >>> 32) = BitVec.ofNat 32 (w.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]

omit [XHost] in
private theorem x15b_u32At0K (ws : List (BitVec 64)) (o : Nat) : u32At ws o 0 = (ws.getD o 0#64).toNat % 2 ^ 32 := by
  simp [u32At]

omit [XHost] in
private theorem x15b_u32At1K (ws : List (BitVec 64)) (o : Nat) :
    u32At ws o 1 = (ws.getD o 0#64).toNat / 2 ^ 32 % 2 ^ 32 := by
  simp [u32At]

omit [XHost] in
private theorem x15b_getD_ne0K {ws : List (BitVec 64)} {p : Nat} (h : (ws.getD p 0#64).toNat ≠ 0) : p < ws.length := by
  rcases Nat.lt_or_ge p ws.length with hp | hp
  · exact hp
  · exfalso; apply h; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]; rfl

omit [XHost] in
private theorem x15b_flagBitsK (f : Option ConLeche.IndFlags) : flagBits f % 256 = 0 := by
  cases f with
  | none => rfl
  | some f =>
    show (256 + 512 * f.isImpredicative.toNat + 1024 * f.isK.toNat + 2048 * f.hasProjections.toNat +
      4096 * f.hasEta.toNat + 8192 * f.hasLargeElim.toNat) % 256 = 0
    omega

omit [XHost] in
/-- A member sits inside BLOCK's words. -/
private theorem x15b_mem_ltK {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    p < ws.length := by
  apply x15b_getD_ne0K
  cases m with
  | indInfo cv caps => rw [h.1]; omega
  | ctorInfo cv nP nF T => rw [h.1]; omega
  | recInfo cv major pre isK rules => rw [h.1]; omega
  | _ => exact (h : False).elim

omit [XHost] in
private theorem x15b_ciWords_posK (m : CInfoH) : 1 ≤ ciWords m := by
  cases m <;> simp only [ciWords] <;> omega

omit [XHost] in
/-- The members of a block are at most BLOCK's words. -/
private theorem x15b_mems_lenK {ws : List (BitVec 64)} {top : Nat} :
    ∀ {p : Nat} {ms : List CInfoH}, MembersAt ws top p ms → ms.length + p ≤ ws.length ∨ ms = []
  | _, [], _ => Or.inr rfl
  | p, m :: ms, ⟨h1, h2⟩ => by
    have hp := x15b_mem_ltK h1
    have hc := x15b_ciWords_posK m
    rcases x15b_mems_lenK h2 with h | h
    · left; simp only [List.length_cons]; omega
    · left; subst h; simp only [List.length_cons, List.length_nil]; omega

omit [XHost] in
/-- The kind byte of a member: 3 exactly on a recursor. -/
private theorem x15b_kindK {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    ((ws.getD p 0#64).toNat % 256 = 3) ↔ ∃ cv mj pr isK rules, m = .recInfo cv mj pr isK rules := by
  cases m with
  | indInfo cv caps =>
    have h0 := h.1; have hf := x15b_flagBitsK caps.flags
    constructor
    · intro h3; omega
    · rintro ⟨_, _, _, _, _, h⟩; cases h
  | ctorInfo cv nP nF T =>
    have h0 := h.1
    constructor
    · intro h3; omega
    · rintro ⟨_, _, _, _, _, h⟩; cases h
  | recInfo cv major pre isK rules =>
    have h0 := h.1
    exact ⟨fun _ => ⟨_, _, _, _, _, rfl⟩, fun _ => by omega⟩
  | _ => exact (h : False).elim

omit [XHost] in
/-- The type handle of a member, the low half of its third word. -/
private theorem x15b_mem_typeK {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    BitVec.ofNat 32 (ws.getD (p + 2) 0#64).toNat = BitVec.ofNat 32 m.cv.type := by
  cases m with
  | indInfo cv caps => show _ = BitVec.ofNat 32 cv.type; rw [h.2.2.1.2.2]
  | ctorInfo cv nP nF T => show _ = BitVec.ofNat 32 cv.type; rw [← h.2.1.2.2, x15b_ofNat32_modK]
  | recInfo cv major pre isK rules => show _ = BitVec.ofNat 32 cv.type; rw [← h.2.1.2.2, x15b_ofNat32_modK]
  | _ => exact (h : False).elim

omit [XHost] in
/-- A rule's right-hand side, the second word of its pair. -/
private theorem x15b_rule_rhsK {ws : List (BitVec 64)} :
    ∀ {p : Nat} {rs : List RecRuleH} {i : Nat} (hi : i < rs.length), RulesAt ws p rs →
      (ws.getD (p + 2 * i + 1) 0#64).toNat = (rs[i]'hi).rhs
  | _, [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | p, ru :: rs, 0, _, h => by simpa using h.2.2.1
  | p, ru :: rs, i + 1, hi, h => by
    have := x15b_rule_rhsK (p := p + 2) (rs := rs) (i := i) (by simp at hi; omega) h.2.2.2.2
    rw [show p + 2 * (i + 1) + 1 = p + 2 + 2 * i + 1 by omega]
    simpa using this

omit [XHost] in
private theorem x15b_off3K (a : BitVec 64) (o n : Nat) (h1 : 1 ≤ n) (h2 : o + 4 * n < 2 ^ 64) :
    (a + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * n) - 4#64 - a).toNat = o + 4 * n - 4 := by
  have e : a + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * n) - 4#64 - a = BitVec.ofNat 64 (o + 4 * n - 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]; omega

omit [XHost] in
private theorem x15b_off4K (a : BitVec 64) (o n : Nat) (h1 : 1 ≤ n) (h2 : o + 4 * n < 2 ^ 64) :
    (a + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * n) - 4#64 - (a + BitVec.ofNat 64 o)).toNat = 4 * (n - 1) := by
  have e : a + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * n) - 4#64 - (a + BitVec.ofNat 64 o) =
      BitVec.ofNat 64 (4 * (n - 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]; omega

/-- The cell below the walk stack's empty top: its offset from STK, and writable. -/
private theorem x15b_stk_storeK {x : HArgs hoistV} {g : Geo} {r13 : BitVec 64} (hgeo : GeoOK x g)
    (hHw : WrOK (hiOf x).hb (hxOf x)) (hR1 : 1 ≤ R0Of x g)
    (h13 : r13 = aS x g + BitVec.ofNat 64 (4 * R0Of x g)) :
    (r13 - 4#64 - aS x g).toNat = 4 * (R0Of x g - 1) ∧ WrOK (r13 - 4#64) 4 := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  have hg := hgeo.2.2.2
  have hR := x15b_R0_leK x g
  have hs : sOff x.o.m g + 4 * R0Of x g ≤ hxOf x := by
    simp only [sOff, R0Of, r10Of] at hg ⊢; omega
  subst h13
  refine ⟨x15b_off4K _ _ _ hR1 (by omega), hHw.within ?_⟩
  show ((hiOf x).hb + BitVec.ofNat 64 (sOff x.o.m g) + BitVec.ofNat 64 (4 * R0Of x g) - 4#64 -
    (hiOf x).hb).toNat + 4 ≤ hxOf x
  rw [x15b_off3K _ _ _ hR1 (by omega)]
  omega

omit [XHost] in
private theorem x15b_offK (a : BitVec 64) (n : Nat) (h : n < 2 ^ 64) : (a + BitVec.ofNat 64 n - a).toNat = n := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [XHost] in
private theorem x15b_off2K (a : BitVec 64) (n c : Nat) (h : n + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 n + BitVec.ofNat 64 c - a).toNat = n + c := by
  rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [XHost] in
private theorem x15b_off5K (a : BitVec 64) (n c d : Nat) (h : n + c + d < 2 ^ 64) :
    (a + BitVec.ofNat 64 n + BitVec.ofNat 64 c + BitVec.ofNat 64 d - a).toNat = n + c + d := by
  rw [BitVec.add_assoc, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]

/-! ## The exits to `wl`: the cut's facts after the push of a root -/

private theorem x15b_wl_preK {x : HArgs hoistV} {g : Geo} {im : FImg} {og : OpG} {w : WalkG}
    {t s s' : MachineData} {fw' : List (BitVec 64)} {v : Nat} {rest' : List Handle}
    (hcom' : Com x t s') (hfix : FixC x g im.fw) (hgeo : GeoOK x g) (hlen : LenC x g im) (hh2 : H2T x g im)
    (hwk : WkAt x g im og w s) (hws : w.ws = []) (hweq : WalkEq x w.k w.seen w.acc w.rest)
    (hr : w.rest = v :: rest') (ha : x15b_AgK im.fw fw')
    (hroom : (dsCur x og w).length < R0Of x g) (hv : v < 2 ^ 32)
    (hrs : RootSt x fw' w.k rest')
    (h22 : fw'.getD 22 0 = BitVec.ofNat 64 1)
    (h17 : fw'.getD 17 0 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - 1))
    (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13.toBitVec = aS x g + BitVec.ofNat 64 (4 * (R0Of x g - 1)))
    (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp) :
    Base x g { im with fw := fw', sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 v) } t s' ∧
      H2T x g { im with fw := fw', sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 v) } ∧
      WkAt x g { im with fw := fw', sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 v) } og
        { w with ws := [v], rest := rest' } s' ∧
      WalkEq x w.k w.seen w.acc ([v] ++ rest') := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hlen
  refine ⟨⟨hcom', x15b_fixCK hfix ha, hgeo, ⟨l1, l2, l3, l4, ?_, l6⟩⟩, x15b_h2tK hh2 ha,
    x15b_wk_pushK hwk hws ha hroom hv hrs h22 h17 h12 h13 hbx hbp, ?_⟩
  · show (im.sk.set _ _).length = _
    rw [List.length_set]; exact l5
  · show WalkEq x w.k w.seen w.acc (v :: rest')
    rw [← hr]; exact hweq

/-- The root state after a flat root `j` pushed. -/
private theorem x15b_rs_flatK {x : HArgs hoistV} {fw' : List (BitVec 64)} {k j : Nat}
    (hl2 : (rootsH (xsOf x)[k]!).length ≤ 2) (hjl : j + 1 ≤ (rootsH (xsOf x)[k]!).length)
    (h24 : fw'.getD 24 0 = 1)
    (h25 : fw'.getD 25 0 = x.d.db + BitVec.ofNat 64 (8 * (4 * (x.o.cells.getD k 0).toNat + 2) + 4 * (j + 1)))
    (h26 : fw'.getD 26 0 = BitVec.ofNat 64 ((rootsH (xsOf x)[k]!).length - (j + 1)))
    (hu : ∀ i < (rootsH (xsOf x)[k]!).length, u32At x.d.dw (4 * (x.o.cells.getD k 0).toNat + 2) i =
      (rootsH (xsOf x)[k]!).getD i 0) :
    RootSt x fw' k ((rootsH (xsOf x)[k]!).drop (j + 1)) :=
  Or.inr (Or.inl ⟨h24, hl2, j + 1, hjl, rfl, h25, h26, hu⟩)

private theorem x15b_rs_nextK {x : HArgs hoistV} {fw' : List (BitVec 64)} {k q' : Nat} {ms' : List CInfoH}
    (hq : q' ≤ x.d.top) (h24 : fw'.getD 24 0 = 2) (h25 : fw'.getD 25 0 = x.d.bb + BitVec.ofNat 64 (8 * q'))
    (h29 : fw'.getD 29 0 = BitVec.ofNat 64 (x.d.top - q')) (hms : MembersAt x.d.bw x.d.top q' ms')
    (h26 : fw'.getD 26 0 = BitVec.ofNat 64 ms'.length) (h27 : fw'.getD 27 0 = 0) :
    RootSt x fw' k (ms'.flatMap rootsCI) :=
  Or.inr (Or.inr ⟨h24, q', ms', hq, h25, h29, hms, h26, Or.inl ⟨h27, rfl⟩⟩)

/-- The root state inside a recursor's rules: rule `j - 1` next. -/
private theorem x15b_rs_ruleK {x : HArgs hoistV} {fw' : List (BitVec 64)} {k q j : Nat} {cv : CValH}
    {mj pr : Nat} {isK : Bool} {rules : List RecRuleH} {ms' : List CInfoH}
    (hq : q ≤ x.d.top) (h24 : fw'.getD 24 0 = 2) (h25 : fw'.getD 25 0 = x.d.bb + BitVec.ofNat 64 (8 * q))
    (h29 : fw'.getD 29 0 = BitVec.ofNat 64 (x.d.top - q))
    (hms : MembersAt x.d.bw x.d.top q (.recInfo cv mj pr isK rules :: ms'))
    (h26 : fw'.getD 26 0 = BitVec.ofNat 64 (ms'.length + 1))
    (hj1 : 1 ≤ j) (hjn : j ≤ rules.length) (hroom : q + 4 + 2 * rules.length ≤ x.d.top)
    (h27 : fw'.getD 27 0 = BitVec.ofNat 64 j) (h28 : fw'.getD 28 0 = BitVec.ofNat 64 rules.length) :
    RootSt x fw' k ((rules.drop (j - 1)).map (·.rhs) ++ ms'.flatMap rootsCI) :=
  Or.inr (Or.inr ⟨h24, q, _, hq, h25, h29, hms, h26,
    Or.inr ⟨j, cv, mj, pr, isK, rules, ms', rfl, hj1, hjn, hroom, h27, h28, rfl⟩⟩)

omit [XHost] in
private theorem x15b_succ64K (n : Nat) (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem x15b_pred64K (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem x15b_subNK (n c : Nat) (h0 : c ≤ n) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem x15b_addNK (a : BitVec 64) (n c : Nat) (h : n + c < 2 ^ 64) :
    a + BitVec.ofNat 64 n + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (n + c) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The push of a root: values, offsets, frame words -/

omit [XHost] in
private theorem x15b_drop_consK {α : Type} (l : List α) (d : α) (j : Nat) (h : j < l.length) :
    l.drop j = l.getD j d :: l.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- A root still to walk is below `2^32` (it decodes). -/
private theorem x15b_v32K {x : HArgs hoistV} {w : WalkG} {v : Handle} {rest' : List Handle}
    (hok : StoreImgOK2 x.st x.img) (hweq : WalkEq x w.k w.seen w.acc w.rest) (hr : w.rest = v :: rest') :
    v < 2 ^ 32 :=
  x15b_h32K hok (hweq.2 v (by rw [hr]; exact List.mem_cons_self))

omit [XHost] in
private theorem x15b_sub4K (a : BitVec 64) (n : Nat) (h1 : 1 ≤ n) (h2 : 4 * n < 2 ^ 64) :
    a + BitVec.ofNat 64 (4 * n) - 4#64 = a + BitVec.ofNat 64 (4 * (n - 1)) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem x15b_ne0K {n : Nat} (hn : n < 2 ^ 64) (h : (BitVec.ofNat 64 n == 0#64) = false) : n ≠ 0 := by
  intro h0; subst h0; exact absurd h (by decide)

omit [XHost] in
private theorem x15b_rdlo32K {ws : List (BitVec 64)} {A : BitVec 64} {p : Nat} (hA : A.toNat = 8 * p) :
    BitVec.setWidth 32 (ws.getD (A.toNat / 8) 0#64) = BitVec.ofNat 32 (ws.getD p 0#64).toNat := by
  rw [hA, show 8 * p / 8 = p by omega, x15b_sw32K]

omit [XHost] in
private theorem x15b_rdhi32K {ws : List (BitVec 64)} {A : BitVec 64} {p : Nat} (hA : A.toNat = 8 * p + 4) :
    BitVec.setWidth 32 (ws.getD (A.toNat / 8) 0#64 >>> (8 * (A.toNat % 8))) =
      BitVec.ofNat 32 ((ws.getD p 0#64).toNat / 2 ^ 32) := by
  rw [hA, show (8 * p + 4) / 8 = p by omega, show 8 * ((8 * p + 4) % 8) = 32 by omega, x15b_hi32K]

omit [XHost] in
/-- The count of rules (the high half of a member's third word), zero-extended. -/
private theorem x15b_rdhiK {ws : List (BitVec 64)} {A : BitVec 64} {p n : Nat} (hA : A.toNat = 8 * p + 4)
    (hn : (ws.getD p 0#64).toNat / 2 ^ 32 = n) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (A.toNat / 8) 0#64 >>> (8 * (A.toNat % 8)))) =
      BitVec.ofNat 64 n := by
  rw [x15b_rdhi32K hA, ← hn]
  apply BitVec.eq_of_toNat_eq
  have := (ws.getD p 0#64).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem x15b_lo_u32K {ws : List (BitVec 64)} {o v : Nat} (h : u32At ws o 0 = v) :
    BitVec.ofNat 32 (ws.getD o 0#64).toNat = BitVec.ofNat 32 v := by
  rw [← h, x15b_u32At0K, x15b_ofNat32_modK]

omit [XHost] in
private theorem x15b_hi_u32K {ws : List (BitVec 64)} {o v : Nat} (h : u32At ws o 1 = v) :
    BitVec.ofNat 32 ((ws.getD o 0#64).toNat / 2 ^ 32) = BitVec.ofNat 32 v := by
  rw [← h, x15b_u32At1K, x15b_ofNat32_modK]

omit [XHost] in
private theorem x15b_k8K {ws : List (BitVec 64)} {A : BitVec 64} {p : Nat} (hA : A.toNat = 8 * p) :
    BitVec.setWidth 8 (ws.getD (A.toNat / 8) 0#64) = 3#8 ↔ (ws.getD p 0#64).toNat % 256 = 3 := by
  rw [hA, show 8 * p / 8 = p by omega]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_setWidth] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    exact h

omit [XHost] in
private theorem x15b_k8fK {ws : List (BitVec 64)} {A : BitVec 64} {p : Nat} (hA : A.toNat = 8 * p)
    (h : (BitVec.setWidth 8 (ws.getD (A.toNat / 8) 0#64) == 3#8) = false) : (ws.getD p 0#64).toNat % 256 ≠ 3 := by
  intro h3
  rw [(x15b_k8K hA).2 h3] at h
  exact absurd h (by decide)

omit [XHost] in
/-- A member that is not a recursor: its one root, its four words. -/
private theorem x15b_nrK {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m)
    (hk : (ws.getD p 0#64).toNat % 256 ≠ 3) : rootsCI m = [m.cv.type] ∧ ciWords m = 4 := by
  cases m with
  | recInfo cv major pre isK rules => exact absurd ((x15b_kindK h).2 ⟨_, _, _, _, _, rfl⟩) hk
  | indInfo cv caps => exact ⟨rfl, rfl⟩
  | ctorInfo cv nP nF T => exact ⟨rfl, rfl⟩
  | _ => exact (h : False).elim

omit [XHost] in
private theorem x15b_mems_shiftK {ws : List (BitVec 64)} {top q q' : Nat} {ms : List CInfoH}
    (h : MembersAt ws top q ms) (he : q = q') : MembersAt ws top q' ms := he ▸ h

omit [XHost] in
private theorem x15b_set_congrK {α : Type} (l : List α) {i i' : Nat} {v v' : α} (hi : i = i') (hv : v = v') :
    l.set i v = l.set i' v' := by
  subst hi; subst hv; rfl

omit [XHost] in
private theorem x15b_inc0K : (0#64 + 1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl

omit [XHost] in
private theorem x15b_pred64'K (n m : Nat) (h0 : 0 < n) (h : n < 2 ^ 64) (hm : n - 1 = m) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 m := by
  subst hm; exact x15b_pred64K n h0 h

omit [XHost] in
private theorem x15b_addN'K (a : BitVec 64) (n c m : Nat) (h : n + c < 2 ^ 64) (hm : n + c = m) :
    a + BitVec.ofNat 64 n + BitVec.ofNat 64 c = a + BitVec.ofNat 64 m := by
  subst hm; exact x15b_addNK a n c h

omit [XHost] in
private theorem x15b_subN'K (n c m : Nat) (h0 : c ≤ n) (h : n < 2 ^ 64) (hm : n - c = m) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 c = BitVec.ofNat 64 m := by
  subst hm; exact x15b_subNK n c h0 h

omit [XHost] in
/-- RTP past a recursor's words. -/
private theorem x15b_advK (a : BitVec 64) (q n : Nat) (h : 8 * (q + 4 + 2 * n) < 2 ^ 64) :
    a + BitVec.ofNat 64 (8 * q) + (BitVec.ofNat 64 n * 2#64 + 4#64) * 8#64 =
      a + BitVec.ofNat 64 (8 * (q + 4 + 2 * n)) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- RTR less a recursor's words. -/
private theorem x15b_sub_roomK (t q n : Nat) (h : q + 4 + 2 * n ≤ t) (ht : t < 2 ^ 64) :
    BitVec.ofNat 64 (t - q) - (BitVec.ofNat 64 n * 2#64 + 4#64) = BitVec.ofNat 64 (t - (q + 4 + 2 * n)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem x15b_ult_roomK {a n : Nat} (ha : a < 2 ^ 64) (hn : n < 2 ^ 32)
    (h : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 n * 2#64 + 4#64) = false) : 4 + 2 * n ≤ a := by
  simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_mul] at h
  omega

omit [XHost] in
private theorem x15b_ult_jnK {n j : Nat} (hn : n < 2 ^ 64) (hj : j + 1 < 2 ^ 64)
    (h : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 j + 1#64) = false) : j + 1 ≤ n := by
  simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, BitVec.toNat_add] at h
  omega

omit [XHost] in
private theorem x15b_ult_jtK {n j : Nat} (hn : n < 2 ^ 64) (hj : j + 1 < 2 ^ 64)
    (h : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 j + 1#64) = true) : n < j + 1 := by
  simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_add] at h
  omega

/-! ## The region -/

set_option hygiene false in
/-- The exit to `dfs`: the expansion of `k` done (`hweq0`: no root left). -/
macro "x15b_dfsK" : tactic => `(tactic| (
  xcut (.dfs g im { og with tg := og.tg.insert w.k (opI x og.o) } (dsCur x og w))
  · exact x15b_dfs_preK ⟨hcom, hfix, hgeo, hlen⟩ hh2 hwk hws hweq0 rfl rfl
  · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
    xsep hm
  · exact x15b_dfs_measK hkM htgk))

set_option hygiene false in
/-- A give-up. -/
macro "x15b_giveK" : tactic => `(tactic| (
  xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)))

set_option hygiene false in
/-- Read frame words through the writes of the path (`getD` over `set`). -/
macro "x15b_fwsK" : tactic => `(tactic| simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT,
  false_and, and_false, true_and, and_true, ↓reduceIte])

set_option hygiene false in
/-- `x15b_fwsK` at a hypothesis. -/
macro "x15b_fwshK " h:ident : tactic => `(tactic| simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff,
  Nat.reduceLT, false_and, and_false, true_and, and_true, ↓reduceIte] at $h:ident)

set_option hygiene false in
/-- The push with ROOM = 0 (`hR1` false) past the `je cl_exhausted`: the branch fact is false. -/
macro "x15b_room0K" : tactic => `(tactic| (
  (try subst hv)
  rename_i hne
  exfalso
  x15b_fwshK hne
  rw [e17', show R0Of x g - (dsCur x og w).length = 0 by omega] at hne
  exact absurd hne (by decide)))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- The region `root` on QUOT and the flat roots (RTK 0 or 1). -/
private theorem x15b_root_ABK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
    (hsel : im.fw.getD 24 0 ≠ 2) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.root g im og w) := by
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2, hwk, hws, hweq⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := id hcom
  have hfl79 : im.fw.length = 79 := hfix.1.1
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, hr12, hr13, hvis, h23, hvc, hrs,
    hrbx, hrbp, hcs⟩ := id hwk
  have hds := hargs.2.1
  have hdl := hds.dlen
  have hnc := hds.nle
  have hbl := hds.blen
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hc58 := hds.cap58
  have hdsz := hds.size
  have hok := hargs.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hacc.2.1.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hacc.2.1.2.2
  have hR0 := x15b_R0_leK x g
  have hsklen : im.sk.length = R0Of x g := hstk.len
  have hroom := hstk.room
  have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
  have hHw : WrOK (hiOf x).hb (hxOf x) := by
    have := hacc.2.2.2.1; rw [hzero, List.length_replicate] at this; exact this
  have hcall : (x.o.cells.getD w.k 0).toNat < x.all.size := hargs.2.2.2.2 w.k hkM
  rw [hws] at hr13 h22 h17 hroom
  simp only [List.length_nil, Nat.sub_zero, Nat.add_zero] at hr13 h22 h17 hroom
  have e17' : im.fw.getD 17 0#64 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length) := h17
  have e22' : im.fw.getD 22 0#64 = 0#64 := h22
  simp only [fr, bodyC, areaC, DeclCells, OrderCells]
  rcases hrs with ⟨h24, hrest⟩ | ⟨h24, hl2, j, hj, hrest, h25, h26, hu⟩ |
    ⟨h24, q, ms, hq, h25, h29, hms, h26, ⟨h27, hrest⟩ | ⟨j, cv, mj, pr, isK, rules, ms', hms', hj1, hjn, hroom',
      h27, h28, hrest⟩⟩
  ·
    have e24 : im.fw.getD 24 0#64 = 0#64 := h24
    have n1 : im.fw.getD 24 0#64 ≠ 1#64 := by rw [e24]; decide
    have n2 : im.fw.getD 24 0#64 ≠ 2#64 := by rw [e24]; decide
    have hweq0 : WalkEq x w.k w.seen w.acc [] := hrest ▸ hweq
    xrun hk
    x15b_dfsK
  ·
    generalize hcdef : (x.o.cells.getD w.k 0).toNat = c at h25 hu hcall
    have hcc : c < x.d.cap := by omega
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · have e25 : im.fw.getD 25 0#64 = x.d.db + BitVec.ofNat 64 (32 * c + 16) := h25.trans (by congr 2; omega)
      have aD : (x.d.db + BitVec.ofNat 64 (32 * c + 16) - x.d.db).toNat = 32 * c + 16 := x15b_offK _ _ (by omega)
      xrun hk
      ·
        rename_i hz
        have hlz : (rootsH (xsOf x)[w.k]!).length = 0 := by
          have := congrArg BitVec.toNat (h26.symm.trans hz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          simpa using this
        have hweq0 : WalkEq x w.k w.seen w.acc [] := by
          rw [hrest, List.drop_zero, List.eq_nil_of_length_eq_zero hlz] at hweq; exact hweq
        x15b_dfsK
      ·
        rename_i hnz
        rw [e25]
        have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 ((rootsH (xsOf x)[w.k]!).length - 0) := h26
        have hL0 : 0 < (rootsH (xsOf x)[w.k]!).length := by
          rw [e26'] at hnz
          have := x15b_ne0K (by omega) hnz
          omega
        have hA0 : (BitVec.ofNat 64 (32 * c + 16)).toNat = 8 * (4 * c + 2) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hr : w.rest = (rootsH (xsOf x)[w.k]!).getD 0 0 :: (rootsH (xsOf x)[w.k]!).drop (0 + 1) :=
          hrest.trans (x15b_drop_consK _ 0 0 hL0)
        by_cases hR1 : 1 ≤ R0Of x g - (dsCur x og w).length
        · obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
          xrun hk
          · x15b_giveK
          · xcut (.wl g { im with
                fw := (((im.fw.set 25 (x.d.db + BitVec.ofNat 64 (32 * c + 16) + 4#64)).set 26
                  (im.fw.getD 26 0#64 - 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
                  (im.fw.getD 22 0#64 + 1#64),
                sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 0 0)) } og
              { w with ws := [(rootsH (xsOf x)[w.k]!).getD 0 0], rest := (rootsH (xsOf x)[w.k]!).drop (0 + 1) })
            · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
                (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
                (by omega) (x15b_v32K hok hweq hr)
                (x15b_rs_flatK (j := 0) hl2 (by omega) (by x15b_fwsK <;> exact h24)
                  (by x15b_fwsK <;> (rw [hcdef]; exact x15b_addN'K _ _ _ _ (by omega) (by omega)))
                  (by x15b_fwsK <;> (rw [e26']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                  (by rw [hcdef]; exact hu))
                (by x15b_fwsK <;> rw [e22', x15b_inc0K])
                (by x15b_fwsK <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
                rfl rfl
            · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
              x15b_fwshK hm
              rw [x15b_set_congrK im.sk (i' := R0Of x g - 1)
                (v' := BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 0 0)) ?skI ?skV] at hm
              case skI => rw [a13]; omega
              case skV => rw [x15b_rdlo32K hA0]; exact x15b_lo_u32K (hu 0 hL0)
              xsep hm
            · exact x15b_wl_measK _ _ hws hr
        · xrun hk
          all_goals first | x15b_giveK | x15b_room0K
    · have e25 : im.fw.getD 25 0#64 = x.d.db + BitVec.ofNat 64 (32 * c + 20) := h25.trans (by congr 2; omega)
      have aD : (x.d.db + BitVec.ofNat 64 (32 * c + 20) - x.d.db).toNat = 32 * c + 20 := x15b_offK _ _ (by omega)
      xrun hk
      · rename_i hz
        have hlz : (rootsH (xsOf x)[w.k]!).length - 1 = 0 := by
          have := congrArg BitVec.toNat (h26.symm.trans hz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          simpa using this
        have hweq0 : WalkEq x w.k w.seen w.acc [] := by
          rw [hrest, List.drop_eq_nil_of_le (by omega)] at hweq; exact hweq
        x15b_dfsK
      ·
        rename_i hnz
        rw [e25]
        have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 ((rootsH (xsOf x)[w.k]!).length - 1) := h26
        have hL1 : 1 < (rootsH (xsOf x)[w.k]!).length := by
          rw [e26'] at hnz
          have := x15b_ne0K (by omega) hnz
          omega
        have hA1 : (BitVec.ofNat 64 (32 * c + 20)).toNat = 8 * (4 * c + 2) + 4 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hr : w.rest = (rootsH (xsOf x)[w.k]!).getD 1 0 :: (rootsH (xsOf x)[w.k]!).drop (1 + 1) :=
          hrest.trans (x15b_drop_consK _ 0 1 hL1)
        by_cases hR1 : 1 ≤ R0Of x g - (dsCur x og w).length
        · obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
          xrun hk
          · x15b_giveK
          · xcut (.wl g { im with
                fw := (((im.fw.set 25 (x.d.db + BitVec.ofNat 64 (32 * c + 20) + 4#64)).set 26
                  (im.fw.getD 26 0#64 - 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
                  (im.fw.getD 22 0#64 + 1#64),
                sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 1 0)) } og
              { w with ws := [(rootsH (xsOf x)[w.k]!).getD 1 0], rest := (rootsH (xsOf x)[w.k]!).drop (1 + 1) })
            · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
                (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
                (by omega) (x15b_v32K hok hweq hr)
                (x15b_rs_flatK (j := 1) hl2 (by omega) (by x15b_fwsK <;> exact h24)
                  (by x15b_fwsK <;> (rw [hcdef]; exact x15b_addN'K _ _ _ _ (by omega) (by omega)))
                  (by x15b_fwsK <;> (rw [e26']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                  (by rw [hcdef]; exact hu))
                (by x15b_fwsK <;> rw [e22', x15b_inc0K])
                (by x15b_fwsK <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
                rfl rfl
            · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
              x15b_fwshK hm
              rw [x15b_set_congrK im.sk (i' := R0Of x g - 1)
                (v' := BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 1 0)) ?skI ?skV] at hm
              case skI => rw [a13]; omega
              case skV => rw [x15b_rdhi32K hA1]; exact x15b_hi_u32K (hu 1 hL1)
              xsep hm
            · exact x15b_wl_measK _ _ hws hr
        · xrun hk
          all_goals first | x15b_giveK | x15b_room0K
    · have z26 : im.fw.getD 26 0#64 = 0#64 := h26.trans (by congr 1; omega)
      have hweq0 : WalkEq x w.k w.seen w.acc [] := by
        rw [hrest, List.drop_eq_nil_of_le (by omega)] at hweq; exact hweq
      xrun hk
      x15b_dfsK
  · exact absurd h24 hsel
  · exact absurd h24 hsel

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- The region `root` on IND, the next member (RTJ 0). -/
private theorem x15b_root_C1K {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
    (hsel : im.fw.getD 24 0 = 2 ∧ im.fw.getD 27 0 = 0) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.root g im og w) := by
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2, hwk, hws, hweq⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := id hcom
  have hfl79 : im.fw.length = 79 := hfix.1.1
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, hr12, hr13, hvis, h23, hvc, hrs,
    hrbx, hrbp, hcs⟩ := id hwk
  have hds := hargs.2.1
  have hdl := hds.dlen
  have hnc := hds.nle
  have hbl := hds.blen
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hc58 := hds.cap58
  have hdsz := hds.size
  have hok := hargs.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hacc.2.1.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hacc.2.1.2.2
  have hR0 := x15b_R0_leK x g
  have hsklen : im.sk.length = R0Of x g := hstk.len
  have hroom := hstk.room
  have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
  have hHw : WrOK (hiOf x).hb (hxOf x) := by
    have := hacc.2.2.2.1; rw [hzero, List.length_replicate] at this; exact this
  have hcall : (x.o.cells.getD w.k 0).toNat < x.all.size := hargs.2.2.2.2 w.k hkM
  rw [hws] at hr13 h22 h17 hroom
  simp only [List.length_nil, Nat.sub_zero, Nat.add_zero] at hr13 h22 h17 hroom
  have e17' : im.fw.getD 17 0#64 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length) := h17
  have e22' : im.fw.getD 22 0#64 = 0#64 := h22
  simp only [fr, bodyC, areaC, DeclCells, OrderCells]
  rcases hrs with ⟨h24, hrest⟩ | ⟨h24, hl2, j, hj, hrest, h25, h26, hu⟩ |
    ⟨h24, q, ms, hq, h25, h29, hms, h26, ⟨h27, hrest⟩ | ⟨j, cv, mj, pr, isK, rules, ms', hms', hj1, hjn, hroom',
      h27, h28, hrest⟩⟩
  · exact absurd (h24.symm.trans hsel.1) (by decide)
  · exact absurd (h24.symm.trans hsel.1) (by decide)
  ·
    have n1 : im.fw.getD 24 0#64 ≠ 1#64 := by rw [show im.fw.getD 24 0#64 = 2#64 from h24]; decide
    have e25 : im.fw.getD 25 0#64 = x.d.bb + BitVec.ofNat 64 (8 * q) := h25
    xrun hk
    ·
      rename_i hz
      have hml := x15b_mems_lenK hms
      have hm0 : ms = [] := by
        rcases hml with hml | hml
        · have := congrArg BitVec.toNat (h26.symm.trans hz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        · exact hml
      have hweq0 : WalkEq x w.k w.seen w.acc [] := by
        rw [hrest, hm0, List.flatMap_nil] at hweq; exact hweq
      x15b_dfsK
    · x15b_giveK
    · rename_i hnz h4 _
      have hq4 : q + 4 ≤ x.d.top := by
        rw [show im.fw.getD 29 0#64 = BitVec.ofNat 64 (x.d.top - q) from h29] at h4
        simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h4
        omega
      have a0 : (x.d.bb + BitVec.ofNat 64 (8 * q) - x.d.bb).toNat = 8 * q := x15b_offK _ _ (by omega)
      have a16 : (x.d.bb + BitVec.ofNat 64 (8 * q) + 16#64 - x.d.bb).toNat = 8 * q + 16 :=
        x15b_off2K _ _ _ (by omega)
      have a20 : (x.d.bb + BitVec.ofNat 64 (8 * q) + 20#64 - x.d.bb).toNat = 8 * q + 20 :=
        x15b_off2K _ _ _ (by omega)
      have a0' : (BitVec.ofNat 64 (8 * q)).toNat = 8 * q := by rw [BitVec.toNat_ofNat]; omega
      have a16' : (BitVec.ofNat 64 (8 * q) + 16#64).toNat = 8 * (q + 2) := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have a20' : (BitVec.ofNat 64 (8 * q) + 20#64).toNat = 8 * (q + 2) + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e29' : im.fw.getD 29 0#64 = BitVec.ofNat 64 (x.d.top - q) := h29
      rw [e25]
      by_cases hR1 : 1 ≤ R0Of x g - (dsCur x og w).length
      · obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
        rcases ms with _ | ⟨mb, ms''⟩
        · exfalso
          have e0 : im.fw.getD 26 0#64 = 0#64 := h26
          rw [e0] at hnz
          exact absurd hnz (by decide)
        have hml : (mb :: ms'').length + q ≤ x.d.bw.length := by
          rcases x15b_mems_lenK hms with h | h
          · exact h
          · exact absurd h (List.cons_ne_nil _ _)
        have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 (mb :: ms'').length := h26
        have hmA := hms.1
        have hmB := hms.2
        xrun hk
        all_goals first | x15b_giveK | skip
        ·
          have hk3 : (BitVec.setWidth 8 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q)).toNat / 8) 0#64) == 3#8) = false := by
            assumption
          obtain ⟨hrc, hcw⟩ := x15b_nrK hmA (x15b_k8fK a0' hk3)
          have hr : w.rest = mb.cv.type :: ms''.flatMap rootsCI := by
            rw [hrest, List.flatMap_cons, hrc]; rfl
          xcut (.wl g { im with
              fw := (((((im.fw.set 28 0#64).set 29 (im.fw.getD 29 0#64 - 4#64)).set 25
                (x.d.bb + BitVec.ofNat 64 (8 * q) + 32#64)).set 26 (im.fw.getD 26 0#64 - 1#64)).set 17
                (im.fw.getD 17 0#64 - 1#64)).set 22 (im.fw.getD 22 0#64 + 1#64),
              sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 mb.cv.type) } og
            { w with ws := [mb.cv.type], rest := ms''.flatMap rootsCI })
          · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
              (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
              (by omega) (x15b_v32K hok hweq hr)
              (x15b_rs_nextK (q' := q + 4) (ms' := ms'') (by omega) (by x15b_fwsK <;> exact h24)
                (by x15b_fwsK <;> exact x15b_addN'K _ _ _ _ (by omega) (by omega))
                (by x15b_fwsK <;> (rw [e29']; exact x15b_subN'K _ _ _ (by omega) (by omega) (by omega)))
                (x15b_mems_shiftK hmB (by rw [hcw]))
                (by x15b_fwsK <;> (rw [e26']; exact x15b_pred64'K _ _ (by simp) (by simp at hml ⊢; omega) (by simp)))
                (by x15b_fwsK <;> exact h27))
              (by x15b_fwsK <;> rw [e22', x15b_inc0K])
              (by x15b_fwsK <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
              rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
              rfl rfl
          · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
            x15b_fwshK hm
            rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 mb.cv.type) ?skI1 ?skV1] at hm
            case skI1 => rw [a13]; omega
            case skV1 => rw [x15b_rdlo32K a16']; exact x15b_mem_typeK hmA
            xsep hm
          · exact x15b_wl_measK _ _ hws hr
        ·
          have hk3 : BitVec.setWidth 8 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q)).toNat / 8) 0#64) = 3#8 := by
            assumption
          obtain ⟨cv, mj, pr, isK, rules, rfl⟩ := (x15b_kindK hmA).1 ((x15b_k8K a0').1 hk3)
          have hN := x15b_rdhiK a20' hmA.2.2.1
          have hnl : rules.length < 2 ^ 32 := by
            have h1 := hmA.2.2.1
            have h2 := (x.d.bw.getD (q + 2) 0#64).isLt
            rw [← h1]
            exact Nat.div_lt_of_lt_mul (by omega)
          have hnz' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>> (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) ==
              0#64) = false := by assumption
          have hrb : (im.fw.getD 29 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD
              ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>>
              (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) * 2#64 + 4#64) = false := by
            assumption
          rw [hN] at hnz' hrb
          rw [e29'] at hrb
          have hroom : 4 + 2 * rules.length ≤ x.d.top - q := x15b_ult_roomK (by omega) hnl hrb
          have hn0 : 1 ≤ rules.length := by
            rcases Nat.eq_zero_or_pos rules.length with h | h
            · rw [h] at hnz'; exact absurd hnz' (by decide)
            · exact h
          have hr : w.rest = cv.type :: ((rules.drop (1 - 1)).map (·.rhs) ++ ms''.flatMap rootsCI) := by
            rw [hrest]; exact rfl
          xcut (.wl g { im with
              fw := (((im.fw.set 28 (BitVec.ofNat 64 rules.length)).set 27 1#64).set 17
                (im.fw.getD 17 0#64 - 1#64)).set 22 (im.fw.getD 22 0#64 + 1#64),
              sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 cv.type) } og
            { w with ws := [cv.type], rest := (rules.drop (1 - 1)).map (·.rhs) ++ ms''.flatMap rootsCI })
          · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
              (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
              (by omega) (x15b_v32K hok hweq hr)
              (x15b_rs_ruleK (j := 1) (by omega) (by x15b_fwsK <;> exact h24) (by x15b_fwsK <;> exact h25)
                (by x15b_fwsK <;> exact h29) hms (by x15b_fwsK <;> exact h26) (Nat.le_refl 1) hn0 (by omega)
                (by x15b_fwsK <;> rfl) (by x15b_fwsK <;> rfl))
              (by x15b_fwsK <;> rw [e22', x15b_inc0K])
              (by x15b_fwsK <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
              rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
              rfl rfl
          · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
            x15b_fwshK hm
            rw [hN] at hm
            rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 cv.type) ?skI2 ?skV2] at hm
            case skI2 => rw [a13]; omega
            case skV2 => rw [x15b_rdlo32K a16']; exact x15b_mem_typeK hmA
            xsep hm
          · exact x15b_wl_measK _ _ hws hr
        ·
          (try subst hv)
          have hk3 : BitVec.setWidth 8 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q)).toNat / 8) 0#64) = 3#8 := by
            assumption
          obtain ⟨cv, mj, pr, isK, rules, rfl⟩ := (x15b_kindK hmA).1 ((x15b_k8K a0').1 hk3)
          have hN := x15b_rdhiK a20' hmA.2.2.1
          have hnl : rules.length < 2 ^ 32 := by
            have h1 := hmA.2.2.1
            have h2 := (x.d.bw.getD (q + 2) 0#64).isLt
            rw [← h1]
            exact Nat.div_lt_of_lt_mul (by omega)
          have hz' : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>> (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) =
              0#64 := by assumption
          have hrb : (im.fw.getD 29 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD
              ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>>
              (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) * 2#64 + 4#64) = false := by
            assumption
          rw [hN] at hz' hrb
          rw [e29'] at hrb
          have hroom : 4 + 2 * rules.length ≤ x.d.top - q := x15b_ult_roomK (by omega) hnl hrb
          have hl0 : rules.length = 0 := by
            have := congrArg BitVec.toNat hz'
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
            simpa using this
          have hr0 : rules = [] := List.eq_nil_of_length_eq_zero hl0
          have hr : w.rest = cv.type :: ms''.flatMap rootsCI := by
            rw [hrest, hr0]; exact rfl
          xcut (.wl g { im with
              fw := (((((im.fw.set 28 (BitVec.ofNat 64 rules.length)).set 29
                (im.fw.getD 29 0#64 - (BitVec.ofNat 64 rules.length * 2#64 + 4#64))).set 25
                (x.d.bb + BitVec.ofNat 64 (8 * q) + (BitVec.ofNat 64 rules.length * 2#64 + 4#64) * 8#64)).set 26
                (im.fw.getD 26 0#64 - 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22 (im.fw.getD 22 0#64 + 1#64),
              sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 cv.type) } og
            { w with ws := [cv.type], rest := ms''.flatMap rootsCI })
          · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
              (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
              (by omega) (x15b_v32K hok hweq hr)
              (x15b_rs_nextK (q' := q + 4 + 2 * rules.length) (ms' := ms'') (by omega) (by x15b_fwsK <;> exact h24)
                (by x15b_fwsK <;> exact x15b_advK _ _ _ (by omega))
                (by x15b_fwsK <;> (rw [e29']; exact x15b_sub_roomK _ _ _ (by omega) (by omega)))
                (x15b_mems_shiftK hmB (by simp only [ciWords]; omega))
                (by x15b_fwsK <;> (rw [e26']; exact x15b_pred64'K _ _ (by simp) (by simp at hml ⊢; omega) (by simp)))
                (by x15b_fwsK <;> exact h27))
              (by x15b_fwsK <;> rw [e22', x15b_inc0K])
              (by x15b_fwsK <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
              rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
              rfl rfl
          · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
            x15b_fwshK hm
            rw [hN] at hm
            rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 cv.type) ?skI3 ?skV3] at hm
            case skI3 => rw [a13]; omega
            case skV3 => rw [x15b_rdlo32K a16']; exact x15b_mem_typeK hmA
            xsep hm
          · exact x15b_wl_measK _ _ hws hr
      · xrun hk
        all_goals first | x15b_giveK | x15b_room0K
  · exfalso
    have z : im.fw.getD 27 0#64 = 0#64 := hsel.2
    have e : im.fw.getD 27 0#64 = BitVec.ofNat 64 j := h27
    rw [e] at z
    have := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
private theorem x15b_root_C2K {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
    (hsel : im.fw.getD 24 0 = 2 ∧ im.fw.getD 27 0 ≠ 0) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.root g im og w) := by
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2, hwk, hws, hweq⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := id hcom
  have hfl79 : im.fw.length = 79 := hfix.1.1
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, hr12, hr13, hvis, h23, hvc, hrs,
    hrbx, hrbp, hcs⟩ := id hwk
  have hds := hargs.2.1
  have hdl := hds.dlen
  have hnc := hds.nle
  have hbl := hds.blen
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hc58 := hds.cap58
  have hdsz := hds.size
  have hok := hargs.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hacc.2.1.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hacc.2.1.2.2
  have hR0 := x15b_R0_leK x g
  have hsklen : im.sk.length = R0Of x g := hstk.len
  have hroom := hstk.room
  have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
  have hHw : WrOK (hiOf x).hb (hxOf x) := by
    have := hacc.2.2.2.1; rw [hzero, List.length_replicate] at this; exact this
  have hcall : (x.o.cells.getD w.k 0).toNat < x.all.size := hargs.2.2.2.2 w.k hkM
  rw [hws] at hr13 h22 h17 hroom
  simp only [List.length_nil, Nat.sub_zero, Nat.add_zero] at hr13 h22 h17 hroom
  have e17' : im.fw.getD 17 0#64 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length) := h17
  have e22' : im.fw.getD 22 0#64 = 0#64 := h22
  simp only [fr, bodyC, areaC, DeclCells, OrderCells]
  rcases hrs with ⟨h24, hrest⟩ | ⟨h24, hl2, j, hj, hrest, h25, h26, hu⟩ |
    ⟨h24, q, ms, hq, h25, h29, hms, h26, ⟨h27, hrest⟩ | ⟨j, cv, mj, pr, isK, rules, ms', hms', hj1, hjn, hroom',
      h27, h28, hrest⟩⟩
  · exact absurd (h24.symm.trans hsel.1) (by decide)
  · exact absurd (h24.symm.trans hsel.1) (by decide)
  · exact absurd h27 hsel.2
  ·
    have n1 : im.fw.getD 24 0#64 ≠ 1#64 := by rw [show im.fw.getD 24 0#64 = 2#64 from h24]; decide
    have hjl : j < 2 ^ 30 := by omega
    have e27 : im.fw.getD 27 0#64 = BitVec.ofNat 64 j := h27
    have n27 : im.fw.getD 27 0#64 ≠ 0#64 := by
      rw [e27]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have e25 : im.fw.getD 25 0#64 = x.d.bb + BitVec.ofNat 64 (8 * q) := h25
    have ercx : (BitVec.ofNat 64 j - 1#64) <<< 4 = BitVec.ofNat 64 (16 * (j - 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
      omega
    have aR : (x.d.bb + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 (16 * (j - 1)) + 40#64 - x.d.bb).toNat =
        8 * q + 16 * (j - 1) + 40 := x15b_off5K _ _ _ _ (by omega)
    xrun hk
    rw [e25, e27, ercx]
    by_cases hR1 : 1 ≤ R0Of x g - (dsCur x og w).length
    · obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
      subst hms'
      have hmA := hms.1
      have hmB := hms.2
      have hi : j - 1 < rules.length := by omega
      have hml : ms'.length + 1 + q ≤ x.d.bw.length := by
        rcases x15b_mems_lenK hms with h | h
        · simpa using h
        · exact absurd h (List.cons_ne_nil _ _)
      have aR' : (x.d.bb + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 (16 * (j - 1)) + 40#64 - x.d.bb).toNat =
          8 * (q + 4 + 2 * (j - 1) + 1) := by rw [aR]; omega
      have e28' : im.fw.getD 28 0#64 = BitVec.ofNat 64 rules.length := h28
      have e29' : im.fw.getD 29 0#64 = BitVec.ofNat 64 (x.d.top - q) := h29
      have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 (ms'.length + 1) := h26
      xrun hk
      all_goals first | x15b_giveK | skip
      ·
        have hjb : ((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).getD 28 0#64).ult (BitVec.ofNat 64 j + 1#64) = false := by
          assumption
        x15b_fwshK hjb
        rw [e28'] at hjb
        have hjn' : j + 1 ≤ rules.length := x15b_ult_jnK (by omega) (by omega) hjb
        have hr : w.rest = (rules[j - 1]'hi).rhs :: ((rules.drop (j + 1 - 1)).map (·.rhs) ++ ms'.flatMap rootsCI) := by
          rw [hrest, List.drop_eq_getElem_cons hi, show j - 1 + 1 = j + 1 - 1 by omega]
          try rfl
        xcut (.wl g { im with
            fw := ((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
              (im.fw.getD 22 0#64 + 1#64),
            sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 (rules[j - 1]'hi).rhs) } og
          { w with ws := [(rules[j - 1]'hi).rhs], rest := (rules.drop (j + 1 - 1)).map (·.rhs) ++ ms'.flatMap rootsCI })
        · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
            (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
            (by omega) (x15b_v32K hok hweq hr)
            (x15b_rs_ruleK (j := j + 1) (by omega) (by x15b_fwsK <;> exact h24) (by x15b_fwsK <;> exact h25)
              (by x15b_fwsK <;> exact h29) hms (by x15b_fwsK <;> exact h26) (by omega) hjn' hroom'
              (by x15b_fwsK <;> exact x15b_succ64K j (by omega)) (by x15b_fwsK <;> exact h28))
            (by x15b_fwsK <;> rw [e22', x15b_inc0K])
            (by x15b_fwsK <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
            rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
            rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          x15b_fwshK hm
          rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 (rules[j - 1]'hi).rhs)
            ?skI4 ?skV4] at hm
          case skI4 => rw [a13]; omega
          case skV4 => rw [x15b_rdlo32K aR', x15b_rule_rhsK hi hmA.2.2.2.2.2]
          xsep hm
        · exact x15b_wl_measK _ _ hws hr
      ·
        have hjb : ((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).getD 28 0#64).ult (BitVec.ofNat 64 j + 1#64) = true := by
          assumption
        x15b_fwshK hjb
        rw [e28'] at hjb
        have hjt : rules.length < j + 1 := x15b_ult_jtK (by omega) (by omega) hjb
        have hr : w.rest = (rules[j - 1]'hi).rhs :: ms'.flatMap rootsCI := by
          rw [hrest, List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (show rules.length ≤ j - 1 + 1 by omega)]
          try rfl
        xcut (.wl g { im with
            fw := ((((((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).set 29
              (im.fw.getD 29 0#64 - (im.fw.getD 28 0#64 * 2#64 + 4#64))).set 25
              (x.d.bb + BitVec.ofNat 64 (8 * q) + (im.fw.getD 28 0#64 * 2#64 + 4#64) * 8#64)).set 26
              (im.fw.getD 26 0#64 - 1#64)).set 27 0#64).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
              (im.fw.getD 22 0#64 + 1#64),
            sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 (rules[j - 1]'hi).rhs) } og
          { w with ws := [(rules[j - 1]'hi).rhs], rest := ms'.flatMap rootsCI })
        · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
            (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
            (by omega) (x15b_v32K hok hweq hr)
            (x15b_rs_nextK (q' := q + 4 + 2 * rules.length) (ms' := ms') (by omega) (by x15b_fwsK <;> exact h24)
              (by x15b_fwsK <;> (rw [e28']; exact x15b_advK _ _ _ (by omega)))
              (by x15b_fwsK <;> (rw [e29', e28']; exact x15b_sub_roomK _ _ _ (by omega) (by omega)))
              (x15b_mems_shiftK hmB (by simp only [ciWords]; omega))
              (by x15b_fwsK <;> (rw [e26']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
              (by x15b_fwsK <;> rfl))
            (by x15b_fwsK <;> rw [e22', x15b_inc0K])
            (by x15b_fwsK <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
            rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
            rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          x15b_fwshK hm
          rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 (rules[j - 1]'hi).rhs)
            ?skI5 ?skV5] at hm
          case skI5 => rw [a13]; omega
          case skV5 => rw [x15b_rdlo32K aR', x15b_rule_rhsK hi hmA.2.2.2.2.2]
          xsep hm
        · exact x15b_wl_measK _ _ hws hr
    · xrun hk
      all_goals first | x15b_giveK | x15b_room0K

/-- **The region `root`** (the roots of the expansion of `k`): by the root state, three lemmas. -/
theorem r_rootK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.root g im og w) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  by_cases h2 : im.fw.getD 24 0 = 2
  · by_cases h7 : im.fw.getD 27 0 = 0
    · exact x15b_root_C1K hk x R ra t g im og w ⟨h2, h7⟩
    · exact x15b_root_C2K hk x R ra t g im og w ⟨h2, h7⟩
  · exact x15b_root_ABK hk x R ra t g im og w h2

end ConLecheX86.F2.Prove.F10.HoistC16
