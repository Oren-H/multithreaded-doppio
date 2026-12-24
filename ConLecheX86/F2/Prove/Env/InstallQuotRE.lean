import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.F2.Prove.Env.InstallQuotReads
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.F2.Roots.Prove.Env.InstallQuotRE
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.Lit
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot
open ConLecheX86.Prove

open ConLecheX86.Prove.Env.QuotAt
open ConLecheX86.Prove.Env.Halves (halves join32 words_halves length_halves)
open ConLecheX86.Prove.Env.InstallQuot (HOK thm0_of_crec rz_of_crec D)

/-! ## Lists -/

theorem re_halves_getD : ∀ (ws : List (BitVec 64)) (i : Nat),
    ((halves ws).getD i 0#32).toNat = (ws.getD (i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32
  | [], i => by simp [halves]
  | w :: ws, 0 => by
    simp only [halves, List.getD_cons_zero, BitVec.extractLsb'_toNat, Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one, Nat.shiftRight_zero]
  | w :: ws, 1 => by
    simp only [halves, List.getD_cons_succ, List.getD_cons_zero, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rfl
  | w :: ws, i + 2 => by
    simp only [halves, List.getD_cons_succ]
    rw [re_halves_getD ws i, show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega,
      List.getD_cons_succ]

theorem re_getD_drop (l : List (BitVec 64)) (n j : Nat) : (l.drop n).getD j 0#64 = l.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem re_halves_drop_u32 (bw : List (BitVec 64)) (lo i : Nat) :
    ((halves (bw.drop lo)).getD i 0#32).toNat = F1.Decl.u32At bw lo i := by
  rw [re_halves_getD, re_getD_drop]; rfl

theorem re_getD32_low {A B : List (BitVec 32)} {j : Nat} {d : BitVec 32} (hj : j < A.length) :
    (A ++ B).getD j d = A.getD j d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hj]

theorem re_getD32_take {l : List (BitVec 32)} {n j : Nat} {d : BitVec 32} (hj : j < n) :
    (l.take n).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]

/-- A word list split at word `n`, the second part's base named `b`. -/
theorem re_split (a b : BitVec 64) (ws : List (BitVec 64)) (n : Nat) (hn : n ≤ ws.length)
    (hb : b = a + BitVec.ofNat 64 (8 * n)) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take n) ∗ (b ↦₆₄* ws.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ws]
  rw [WordList.words_append, List.length_take, Nat.min_eq_left hn, hb]

/-- The same, the second part as u32 cells. -/
theorem re_split32 (a b : BitVec 64) (ws : List (BitVec 64)) (n : Nat) (hn : n ≤ ws.length)
    (hb : b = a + BitVec.ofNat 64 (8 * n)) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take n) ∗ X86WP.Heap.pointsToWords32 b (halves (ws.drop n)) := by
  rw [re_split a b ws n hn hb, words_halves b]

theorem re_getD_mid {A B C : List (BitVec 64)} {j : Nat} {d : BitVec 64} (hj : j < B.length) :
    (A ++ (B ++ C)).getD (A.length + j) d = B.getD j d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj]

theorem re_getD_mid' {A B C : List (BitVec 64)} {n j : Nat} {d : BitVec 64} (hA : A.length = n)
    (hj : j < B.length) : (A ++ (B ++ C)).getD (n + j) d = B.getD j d := by
  rw [← hA]; exact re_getD_mid hj

theorem re_getD_low {A B : List (BitVec 64)} {j : Nat} {d : BitVec 64} (hj : j < A.length) :
    (A ++ B).getD j d = A.getD j d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hj]

theorem re_getD_high {A B : List (BitVec 64)} {j : Nat} {d : BitVec 64} (hj : A.length ≤ j) :
    (A ++ B).getD j d = B.getD (j - A.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hj]

theorem re_name_node {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have := ConLecheX86.Link.decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN this⟩
  | str p y => obtain ⟨ph, xh, hv, -⟩ := this; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p y => obtain ⟨ph, hv, -⟩ := this; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

/-- Name word 0: the name is not declared. -/
theorem re_undeclared {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {h : Handle} {v : NodeN}
    (hr : EnvRep st (EnvV.ofT E wk) img e) (hn : st.node? h = some (.n v)) (h0 : nw img.us h = 0) :
    E.declared st h = false := by
  have hd : st.declOf h = 0 := ((hr.word h v hn).1).2 h0
  show (EnvT.findH st E h).isSome = false
  delta EnvT.findH
  rw [hd]
  rfl

/-- A live handle is below `2^32`. -/
theorem re_live_lt {st : Store} (hwf : st.WF) {h : Handle} (hn : (st.nodes[h]?).isSome = true) : h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  exact Nat.lt_of_lt_of_le (lt_top_of_nodes hwf hent) (Nat.le_trans hwf.top_le hwf.cap_le)

/-- A node's handle is below `2^32`. -/
theorem re_node_lt {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) : h < 2 ^ 32 := by
  unfold Store.node? at hn
  cases hent : st.nodes[h]? with
  | none => rw [hent] at hn; cases hn
  | some ent => exact re_live_lt hwf (by rw [hent]; rfl)

/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem re_any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-! ## The call's ghost and the CREC it writes -/

variable [XHost]

def re_cvArgs (V : Tables2) (x : Args V) : InstallCv.Args where
  us := x.img.us
  hs := x.hs
  lr := x.lr
  eb := x.e.eb
  et := x.e.et
  fr := x.e.ews.drop x.e.et
  ls := halves (x.d.bw.drop (lpsOff V x))
  n := x.cv.name

def re_e2 (V : Tables2) (x : Args V) (u : MachineData) : EnvImg :=
  { x.e with ews := x.e.ews.take x.e.et ++ (InstallCv.crec u (re_cvArgs V x) ++
      (x.e.ews.drop x.e.et).drop (InstallCv.size (re_cvArgs V x))), et := x.e.et + InstallCv.size (re_cvArgs V x) }

theorem re_ls_len (V : Tables2) (x : Args V) :
    (re_cvArgs V x).ls.length = 2 * (x.d.bw.length - lpsOff V x) := by
  show (halves (x.d.bw.drop (lpsOff V x))).length = _
  rw [length_halves, List.length_drop]

theorem re_cnt {V : Tables2} {x : Args V} (hlps : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps) :
    InstallCv.cnt (re_cvArgs V x) = x.cv.lps.length := by
  show ((halves (x.d.bw.drop (lpsOff V x))).getD 0 0#32).toNat = _
  rw [re_halves_drop_u32]; exact hlps.2.1

theorem re_size {V : Tables2} {x : Args V} (hlps : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps) :
    InstallCv.size (re_cvArgs V x) = 6 + (x.cv.lps.length + 2) / 2 := by
  unfold InstallCv.size; rw [re_cnt hlps]

theorem re_cnt_le {V : Tables2} {x : Args V} (hlps : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps)
    (htop : x.d.top ≤ x.d.bw.length) : InstallCv.cnt (re_cvArgs V x) + 1 ≤ (re_cvArgs V x).ls.length := by
  rw [re_cnt hlps, re_ls_len]
  have h1 := hlps.1
  unfold F1.Decl.lpsWords at h1
  omega

theorem re_crec_len {y : InstallCv.Args} (u : MachineData) (h : InstallCv.cnt y + 1 ≤ y.ls.length) :
    (InstallCv.crec u y).length = InstallCv.size y := by
  unfold InstallCv.crec
  rw [List.length_append, Halves.length_join32 _ (InstallCv.cells_even y h), InstallCv.cells_len y h]
  have : 6 ≤ InstallCv.size y := by unfold InstallCv.size; omega
  simp only [InstallCv.hdr, List.length_cons, List.length_nil]
  omega

theorem re_crec_hdr {y : InstallCv.Args} (u : MachineData) {j : Nat} {d : BitVec 64} (hj : j < 6) :
    (InstallCv.crec u y).getD j d = (InstallCv.hdr u y).getD j d := by
  unfold InstallCv.crec
  exact re_getD_low (by simp only [InstallCv.hdr, List.length_cons, List.length_nil]; omega)

theorem re_u32_crec {y : InstallCv.Args} (u : MachineData) (A C : List (BitVec 64)) {n : Nat} (hA : A.length = n)
    (h : InstallCv.cnt y + 1 ≤ y.ls.length) {i : Nat} (hi : i < InstallCv.cnt y + 1) :
    Env.u32At (A ++ (InstallCv.crec u y ++ C)) (n + 6) i = (y.ls.getD i 0#32).toNat := by
  subst hA
  have hev := InstallCv.cells_even y h
  have hcl := InstallCv.cells_len y h
  have hlen := re_crec_len u h
  have hiC : i < (InstallCv.cells y).length := by unfold InstallCv.size at hcl; omega
  show Store.fld ((A ++ (InstallCv.crec u y ++ C)).getD (A.length + 6 + i / 2) 0) (32 * (i % 2)) 32 = _
  rw [show A.length + 6 + i / 2 = A.length + (6 + i / 2) by omega,
    re_getD_mid (by rw [hlen]; unfold InstallCv.size at hcl ⊢; omega)]
  unfold InstallCv.crec
  rw [re_getD_high (by simp only [InstallCv.hdr, List.length_cons, List.length_nil]; omega)]
  simp only [InstallCv.hdr, List.length_cons, List.length_nil, show 6 + i / 2 - (0 + 1 + 1 + 1 + 1 + 1 + 1) = i / 2
    by omega]
  have e := Halves.u32At_join32 (InstallCv.cells y) hev i hiC
  have e2 := congrArg BitVec.toNat e
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at e2
  show _ / 2 ^ (32 * (i % 2)) % 2 ^ 32 = _
  rw [e2]
  unfold InstallCv.cells
  rw [re_getD32_low (by simp only [List.length_take]; omega), re_getD32_take hi]
  rfl

theorem re_getD64_take {l : List (BitVec 64)} {n j : Nat} {d : BitVec 64} (hj : j < n) :
    (l.take n).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]

/-- **A record that is neither an IND nor a REC has only its level list as a tail**: the kind's own tails are
nothing (`KTails`'s last arm) and one run is apart from itself. -/
theorem re_ktails {ws : List (BitVec 64)} {o : Nat} {c : CInfoH} (hkc : ckOf c ≠ 4 ∧ ckOf c ≠ 6) :
    Laid.KTails ws o c ∧ Laid.TailsApart ws o c := by
  cases c <;> first
    | exact ⟨trivial, List.pairwise_singleton _ _⟩
    | exact absurd rfl hkc.1
    | exact absurd rfl hkc.2

/-- **The install's ENV and arena images make `PushOK`** (the CREC that `env_install_cv` wrote at the old top,
read through `crecOK_cv`; its kind words through `hkind`). The eighteenth conjunct needs `hkc`: a quotient pin is an AXIOM or a CTOR record, so its level list is its only tail and
its kind byte is not a REC's. -/
theorem re_pushOK {V : Tables2} {x : Args V} {u : MachineData} {c : CInfoH} {kd hi : Nat}
    (het : x.e.et ≤ x.e.ews.length) (hcap : x.e.ews.length ≤ 2 ^ 32)
    (hroom : InstallCv.size (re_cvArgs V x) ≤ (re_cvArgs V x).fr.length)
    (hlps : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps) (htop : x.d.top ≤ x.d.bw.length)
    (hccv : c.cv = x.cv) (hname : x.cv.name < 2 ^ 32) (hty : x.cv.type < 2 ^ 32)
    (hdx : u.regs.rdx.toBitVec.toNat % 2 ^ 32 = kd) (hcx : u.regs.rcx.toBitVec.toNat % 2 ^ 32 = x.cv.type)
    (h8 : u.regs.r8.toBitVec.toNat % 2 ^ 32 = hi)
    (hkind : ∀ (ws : List (BitVec 64)) (lim o sz : Nat), ws.getD o 0 = pack kd sz → sz < 2 ^ 32 →
      ws.getD (o + 2) 0 = pack x.cv.type hi → ws.getD (o + 3) 0 = u.regs.r9.toBitVec → KindAt ws lim o c)
    (hkc : ckOf c ≠ 4 ∧ ckOf c ≠ 6 ∧ ckOf c ≠ 3) :
    PushOK x.img x.e c { x.img with us := setNW x.img.us x.cv.name x.e.et } (re_e2 V x u) := by
  have hcl := re_cnt_le hlps htop
  have hcnt := re_cnt hlps
  have hsz := re_size hlps
  have hfr : (re_cvArgs V x).fr.length = x.e.ews.length - x.e.et := List.length_drop ..
  have hlen := re_crec_len u hcl
  have hA : (x.e.ews.take x.e.et).length = x.e.et := by rw [List.length_take]; omega
  have hkd : kd < 2 ^ 32 := by rw [← hdx]; exact Nat.mod_lt _ (by decide)
  have hhi : hi < 2 ^ 32 := by rw [← h8]; exact Nat.mod_lt _ (by decide)
  have hszl : InstallCv.size (re_cvArgs V x) < 2 ^ 32 := InstallCv.size_lt _
  have hE : ∀ j, j < 6 → (re_e2 V x u).ews.getD (x.e.et + j) 0 = (InstallCv.hdr u (re_cvArgs V x)).getD j 0 := by
    intro j hj
    show (x.e.ews.take x.e.et ++ (InstallCv.crec u (re_cvArgs V x) ++ _)).getD (x.e.et + j) 0 = _
    rw [re_getD_mid' hA (by rw [hlen]; unfold InstallCv.size; omega), re_crec_hdr u hj]
  have h0 : (re_e2 V x u).ews.getD x.e.et 0 = pack kd (InstallCv.size (re_cvArgs V x)) := by
    have := hE 0 (by decide); rw [Nat.add_zero] at this; rw [this, ← hdx]; rfl
  have h1 : (re_e2 V x u).ews.getD (x.e.et + 1) 0 = pack c.cv.name (x.e.et + 6) := by
    rw [hE 1 (by decide), hccv]; rfl
  have h2 : (re_e2 V x u).ews.getD (x.e.et + 2) 0 = pack x.cv.type hi := by
    rw [hE 2 (by decide), ← hcx, ← h8]; rfl
  have h3 : (re_e2 V x u).ews.getD (x.e.et + 3) 0 = u.regs.r9.toBitVec := by
    rw [hE 3 (by decide)]; rfl
  have h5 : (re_e2 V x u).ews.getD (x.e.et + 5) 0 = 0#64 := by
    rw [hE 5 (by decide)]; rfl
  have hu : ∀ i, i < InstallCv.cnt (re_cvArgs V x) + 1 →
      Env.u32At (re_e2 V x u).ews (x.e.et + 6) i = F1.Decl.u32At x.d.bw (lpsOff V x) i := by
    intro i hi
    show Env.u32At (x.e.ews.take x.e.et ++ (InstallCv.crec u (re_cvArgs V x) ++ _)) (x.e.et + 6) i = _
    rw [re_u32_crec u _ _ hA hcl hi]
    exact re_halves_drop_u32 _ _ _
  have hcvs : x.e.et + cvSize c.cv.lps.length = x.e.et + InstallCv.size (re_cvArgs V x) := by
    rw [hccv, hsz]; rfl
  have hcrec : CRecOK (re_e2 V x u).ews (x.e.et + cvSize c.cv.lps.length) x.e.et c := by
    refine crecOK_cv (by rw [hccv]; exact hname) (by omega) h1 ?_ ?_ ?_ ?_
    · rw [h2, hccv]; exact fld_pack_lo hty hhi
    · rw [hu 0 (by omega), hccv]; exact hlps.2.1
    · intro i hi
      have hi' : i < x.cv.lps.length := by rw [← hccv]; exact hi
      rw [hu (i + 1) (by omega)]
      have := hlps.2.2 i hi'
      rw [this]
      simp only [hccv]
    · exact hkind _ _ _ _ h0 hszl h2 h3
  refine ⟨by rw [hccv], rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (x.e.ews.take x.e.et ++ (InstallCv.crec u (re_cvArgs V x) ++ _)).length = _
    rw [List.length_append, List.length_append, hA, hlen, List.length_drop]
    rw [hfr] at hroom
    rw [List.length_drop]
    omega
  · intro j hj
    show (x.e.ews.take x.e.et ++ _).getD j 0 = _
    rw [re_getD_low (by omega), re_getD64_take hj]
  · rw [crecSize_pack h0 hkd hszl]; rfl
  · show x.e.et + InstallCv.size (re_cvArgs V x) ≤ _
    omega
  · show CRecOK _ (x.e.et + InstallCv.size (re_cvArgs V x)) _ _
    rw [← hcvs]; exact hcrec
  · exact c5Of_zero h5
  ·
    have hkOf : kindOf (re_e2 V x u).ews x.e.et = ckOf c := hcrec.kind
    have h6 : 6 ≤ crecSize (re_e2 V x u).ews x.e.et := by
      rw [crecSize_pack h0 hkd hszl, hsz]; omega
    have hl : fld ((re_e2 V x u).ews.getD (x.e.et + 1) 0) 32 32 = x.e.et + 6 := by
      rw [h1]; exact fld_pack_hi (by rw [hccv]; exact hname) (by rw [hfr] at hroom; omega)
    have hin : x.e.et + 6 + listWords c.cv.lps.length ≤ x.e.et + crecSize (re_e2 V x u).ews x.e.et := by
      rw [crecSize_pack h0 hkd hszl, hsz, hccv]
      show x.e.et + 6 + (x.cv.lps.length + 2) / 2 ≤ _
      omega
    have hk6 : kindOf (re_e2 V x u).ews x.e.et ≠ 6 := by rw [hkOf]; exact hkc.2.1
    exact ⟨⟨⟨h6, Or.inr (Or.inr ⟨by omega, by rw [hl]; exact hin⟩), (re_ktails ⟨hkc.1, hkc.2.1⟩).1,
      (re_ktails ⟨hkc.1, hkc.2.1⟩).2⟩, Laid.fireAtW_of_kind hk6, Laid.fireNamed_of_kind hk6⟩,
      thm0_of_crec hcrec hkc.2.2, rz_of_crec hcrec hkc.2.1⟩

/-! ## The cells at the jump and at the return -/

def re_rest (V : Tables2) (x : Args V) (S r : BitVec 64) : SepProp :=
  memRegion (r - BitVec.ofNat 64 D) D ∗
  ((((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗
  V.cells S x.vi ∗
  (((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ ((S + 544#64) ↦₆₄ (x.e.rb + BitVec.ofNat 64 (8 * x.e.rt))) ∗
    ((S + 1392#64) ↦₆₄ x.e.rb) ∗ ((S + 1400#64) ↦₆₄ x.e.ob) ∗ ((S + 1448#64) ↦₆₄ x.e.mb) ∗
    (x.e.eb ↦₆₄* x.e.ews.take x.e.et) ∗ (x.e.ob ↦₆₄* x.e.ows) ∗ (x.e.mb ↦₆₄* x.e.mws) ∗ (x.e.rb ↦₆₄* x.e.rws)) ∗
  (((S + 1080#64) ↦₆₄ x.d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 x.d.n) ∗
    ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 x.d.cap) ∗ ((S + 1112#64) ↦₆₄ x.d.bb) ∗
    ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 x.d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 x.d.bcap) ∗
    (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw.take (lpsOff V x))))

theorem re_y_us (V : Tables2) (x : Args V) : (re_cvArgs V x).us = x.img.us := rfl
theorem re_y_hs (V : Tables2) (x : Args V) : (re_cvArgs V x).hs = x.hs := rfl
theorem re_y_lr (V : Tables2) (x : Args V) : (re_cvArgs V x).lr = x.lr := rfl
theorem re_y_eb (V : Tables2) (x : Args V) : (re_cvArgs V x).eb = x.e.eb := rfl
theorem re_y_et (V : Tables2) (x : Args V) : (re_cvArgs V x).et = x.e.et := rfl
theorem re_y_fr (V : Tables2) (x : Args V) : (re_cvArgs V x).fr = x.e.ews.drop x.e.et := rfl
theorem re_y_ls (V : Tables2) (x : Args V) : (re_cvArgs V x).ls = halves (x.d.bw.drop (lpsOff V x)) := rfl
theorem re_y_n (V : Tables2) (x : Args V) : (re_cvArgs V x).n = x.cv.name := rfl
theorem re_y_top (V : Tables2) (x : Args V) :
    InstallCv.top (re_cvArgs V x) = x.e.eb + BitVec.ofNat 64 (8 * x.e.et) := rfl

theorem re_y_lim {V : Tables2} {x : Args V} (het : x.e.et ≤ x.e.ews.length) :
    InstallCv.lim (re_cvArgs V x) = x.e.eb + BitVec.ofNat 64 (8 * x.e.ews.length) := by
  unfold InstallCv.lim
  rw [re_y_top, re_y_fr, List.length_drop, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; omega

theorem re_top_size {V : Tables2} {x : Args V} :
    InstallCv.top (re_cvArgs V x) + BitVec.ofNat 64 (8 * InstallCv.size (re_cvArgs V x)) =
      x.e.eb + BitVec.ofNat 64 (8 * (x.e.et + InstallCv.size (re_cvArgs V x))) := by
  rw [re_y_top, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; omega

/-- **The cells at the jump**: `envCvC`'s pre (ENV split at its top, BLOCK at the list) beside `re_rest` and `R`. -/
theorem re_pre_ent {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {u : MachineData} {B S : BitVec 64}
    (hB : u.regs.r15.toBitVec = B) (hS : u.regs.r14.toBitVec = S) (hsi : u.regs.rsi.toBitVec = lpsAddr V x)
    (het : x.e.et ≤ x.e.ews.length) (hlo : lpsOff V x ≤ x.d.bw.length) :
    ((u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (Cells V x B S ∗ R)) ⊢
      ((u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (InstallCv.envCvC.pre (re_cvArgs V x) u.noMem ∗ (re_rest V x S u.regs.rsp.toBitVec ∗ R))) := by
  rw [InstallCv.envCvC_pre]
  unfold InstallCv.cellsPre re_rest
  delta Cells CellsAt StoreCells2 EnvCells F1.Decl.DeclCells
  show _ ⊢ ((u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    ((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec _ ∗ X86WP.Heap.pointsToWords32 (u.regs.r14.toBitVec + 8192#64) _ ∗ ((u.regs.r14.toBitVec + 704#64) ↦₆₄ _) ∗
      ((u.regs.r14.toBitVec + 1248#64) ↦₆₄ _) ∗ ((u.regs.r14.toBitVec + 1256#64) ↦₆₄ _) ∗
      ((u.regs.r14.toBitVec + 1264#64) ↦₆₄ _) ∗ (_ ↦₆₄* _) ∗ X86WP.Heap.pointsToWords32 u.regs.rsi.toBitVec _) ∗ _))
  rw [hB, hS, hsi, re_y_us, re_y_hs, re_y_lr, re_y_eb, re_y_top, re_y_lim het, re_y_fr, re_y_ls,
    re_split x.e.eb (x.e.eb + BitVec.ofNat 64 (8 * x.e.et)) x.e.ews x.e.et het rfl,
    re_split32 x.d.bb (lpsAddr V x) x.d.bw (lpsOff V x) hlo rfl, memRegion_zero, SepProp.emp_sepConj]
  xent

theorem re_e2_ews (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).ews = x.e.ews.take x.e.et ++
    (InstallCv.crec u (re_cvArgs V x) ++ (x.e.ews.drop x.e.et).drop (InstallCv.size (re_cvArgs V x))) := rfl
theorem re_e2_et (V : Tables2) (x : Args V) (u : MachineData) :
    (re_e2 V x u).et = x.e.et + InstallCv.size (re_cvArgs V x) := rfl
theorem re_e2_eb (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).eb = x.e.eb := rfl
theorem re_e2_n (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).n = x.e.n := rfl
theorem re_e2_rb (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).rb = x.e.rb := rfl
theorem re_e2_rt (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).rt = x.e.rt := rfl
theorem re_e2_ob (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).ob = x.e.ob := rfl
theorem re_e2_ows (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).ows = x.e.ows := rfl
theorem re_e2_mb (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).mb = x.e.mb := rfl
theorem re_e2_mws (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).mws = x.e.mws := rfl
theorem re_e2_rws (V : Tables2) (x : Args V) (u : MachineData) : (re_e2 V x u).rws = x.e.rws := rfl

/-- `QPost` from its cells, the store unchanged (`st1 = x.st`, `img1 = x.img`, `vi1 = x.vi`). -/
theorem re_qpost {V : Tables2} {x : Args V} {B S : BitVec 64} {c : CInfoH} {img2 : StoreImg2} {e2 : EnvImg}
    (hP : quotAtHF2 x.st x.q x.cv = some (c, x.st) ∧ StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ V.acc S x.vi ∧
      Grow2 x.img x.img ∧ x.E.declared x.st c.cv.name = false ∧ EnvRep x.st (EnvV.ofT x.E x.wk) x.img x.e)
    (hpush : PushOK x.img x.e c img2 e2) :
    (V.cells S x.vi ∗ F1.Decl.DeclCells S x.d ∗ (StoreCells2 B S img2 ∗ EnvCells S e2 ∗
      ((S + 704#64) ↦₆₄ ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr img2.us x.hs c.cv.name) ∗
      X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs)) ⊢ QPost V x B S := by
  unfold QPost
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro c)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro x.st)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro x.img)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro x.vi)
  refine SepProp.entails_trans ?_ (SepProp.pure_intro hP)
  refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right ?_)
  unfold installPostL
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img2)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro e2)
  exact SepProp.pure_intro hpush

/-- **The cells at the return** of `env_install_cv`: with `re_rest` and `R` beside, the stack reservation and
`QPost`. -/
theorem re_post_ent {V : Tables2} {x : Args V} {R : SepProp} {u w : MachineData} {B S r : BitVec 64} {c : CInfoH}
    (hB : u.regs.r15.toBitVec = B) (hS : u.regs.r14.toBitVec = S) (hsi : u.regs.rsi.toBitVec = lpsAddr V x)
    (het : x.e.et ≤ x.e.ews.length) (hlo : lpsOff V x ≤ x.d.bw.length) (hccv : c.cv = x.cv)
    (hlen : (re_e2 V x u).ews.length = x.e.ews.length)
    (hP : quotAtHF2 x.st x.q x.cv = some (c, x.st) ∧ StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ V.acc S x.vi ∧
      Grow2 x.img x.img ∧ x.E.declared x.st c.cv.name = false ∧ EnvRep x.st (EnvV.ofT x.E x.wk) x.img x.e)
    (hpush : PushOK x.img x.e c { x.img with us := setNW x.img.us x.cv.name x.e.et } (re_e2 V x u)) :
    (InstallCv.envCvC.post (re_cvArgs V x) u w ∗ (re_rest V x S r ∗ R)) ⊢
      memRegion (r - BitVec.ofNat 64 D) D ∗ (QPost V x B S ∗ R) := by
  refine SepProp.entails_trans ?_ (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (re_qpost hP hpush)))
  show (InstallCv.cellsPost _ _ ∗ _) ⊢ _
  unfold InstallCv.cellsPost re_rest
  delta StoreCells2 EnvCells F1.Decl.DeclCells
  rw [hlen, re_e2_ews, re_e2_eb, re_e2_et, re_e2_n, re_e2_rb, re_e2_rt, re_e2_ob, re_e2_ows, re_e2_mb, re_e2_mws,
    re_e2_rws]
  rw [WordList.words_append x.e.eb (x.e.ews.take x.e.et), List.length_take, Nat.min_eq_left het]
  rw [hB, hS, hsi, re_y_us, re_y_hs, re_y_lr, re_y_eb, re_y_et, re_y_n, re_nameSet, re_top_size, re_y_lim het,
    re_y_fr, re_y_ls, re_y_top, re_split32 x.d.bb (lpsAddr V x) x.d.bw (lpsOff V x) hlo rfl, hccv]
  xent

/-! ## The tail jump -/

/-- The ten literal names' H slots hold name nodes, whose name words lie in the arena. -/
theorem re_lit_slots {st : Store} {img : StoreImg2} {wk : Wk} {hs : List (BitVec 32)} (hok : StoreImgOK2 st img)
    (hwk : WkOK st wk) (hh : HOK wk hs) : ∀ i ∈ LitRes.litSlots, LitRes.hsl hs i + 5 ≤ img.us.length := by
  have key : ∀ k : WkN, LitRes.hsl hs k.idx + 5 ≤ img.us.length := by
    intro k
    have e : LitRes.hsl hs k.idx = wk.get k := (hh k).2
    obtain ⟨v, hv⟩ := re_name_node (hwk k)
    rw [e]
    exact Nat.le_of_lt (name_word_lt hok hv)
  intro i hi
  simp only [LitRes.litSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key .natName
  · exact key .natZeroName
  · exact key .natSuccName
  · exact key .byteArrayName
  · exact key .byteArrayMkName
  · exact key .arrayName
  · exact key .arrayMkName
  · exact key .uint8Name
  · exact key .uint8OfNatName
  · exact key .listName
  · exact key .listNilName
  · exact key .listConsName
  · exact key .stringName
  · exact key .stringOfByteArrayName
  · exact key .charOfNatName

/-- An outcome of `env_install_cv` entered by the tail jump in `u` is an outcome of `env_install_quot` entered in
`t` (the same stack pointer; the frame `re_rest ∗ R`). -/
theorem re_out {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t u : MachineData} {st : MachineState}
    {c : CInfoH} {kd hi : Nat}
    (hsp : u.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t u) (h14 : u.regs.r14 = t.regs.r14)
    (h15 : u.regs.r15 = t.regs.r15) (hkept : Kept t u)
    (hsi : u.regs.rsi.toBitVec = lpsAddr V x)
    (het : x.e.et ≤ x.e.ews.length) (hcap : x.e.ews.length ≤ 2 ^ 32)
    (hlps : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps) (htop : x.d.top ≤ x.d.bw.length)
    (hccv : c.cv = x.cv) (hname : x.cv.name < 2 ^ 32) (hty : x.cv.type < 2 ^ 32)
    (hdx : u.regs.rdx.toBitVec.toNat % 2 ^ 32 = kd) (hcx : u.regs.rcx.toBitVec.toNat % 2 ^ 32 = x.cv.type)
    (h8 : u.regs.r8.toBitVec.toNat % 2 ^ 32 = hi)
    (hkind : ∀ (ws : List (BitVec 64)) (lim o sz : Nat), ws.getD o 0 = pack kd sz → sz < 2 ^ 32 →
      ws.getD (o + 2) 0 = pack x.cv.type hi → ws.getD (o + 3) 0 = u.regs.r9.toBitVec → KindAt ws lim o c)
    (hkc : ckOf c ≠ 4 ∧ ckOf c ≠ 6 ∧ ckOf c ≠ 3)
    (hP : quotAtHF2 x.st x.q x.cv = some (c, x.st) ∧ StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
      V.acc t.regs.r14.toBitVec x.vi ∧ Grow2 x.img x.img ∧ x.E.declared x.st c.cv.name = false ∧
      EnvRep x.st (EnvV.ofT x.E x.wk) x.img x.e)
    (ho : InstallCv.envCvC.Outcome 0 (re_cvArgs V x) (re_rest V x t.regs.r14.toBitVec u.regs.rsp.toBitVec ∗ R) ra u
      st) :
    (installQuotC V).Outcome D x R ra t st := by
  have hlo : lpsOff V x ≤ x.d.bw.length := by
    have := hlps.1; unfold F1.Decl.lpsWords at this; omega
  rcases ho with ⟨hpc, ⟨hrsp, hdf', hsv, hmm⟩, hk, hres⟩ | ⟨he, hany⟩
  · have hroom : InstallCv.size (re_cvArgs V x) ≤ (re_cvArgs V x).fr.length := hres.2.2.2.2
    have hpush := re_pushOK (u := u) het hcap hroom hlps htop hccv hname hty hdx hcx h8 hkind hkc
    have hlen : (re_e2 V x u).ews.length = x.e.ews.length := hpush.2.2.1
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
    refine Or.inl ⟨hpc, ⟨?_, hdf', ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩,
      ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, trivial⟩
    · rw [hrsp, hsp]
    · have h1 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun m' hm' => sat_join_owned (by decide) hm') hmm)
      rw [memRegion_zero, SepProp.emp_sepConj] at h1
      have hent := re_post_ent (R := R) (u := u) (w := st.data.noMem) (B := t.regs.r15.toBitVec)
        (S := t.regs.r14.toBitVec) (r := u.regs.rsp.toBitVec) (c := c) (by rw [h15]) (by rw [h14]) hsi het hlo
        hccv hlen hP hpush
      have h2 := SepProp.Satisfies.mono (SepProp.sepConj_mono_right hent) h1
      rw [hsp] at h2
      exact sysv_ret_mem (by decide) h2
  · obtain ⟨hg, e14, e15, edf, ek⟩ := he
    refine Or.inr ⟨⟨hg, e14.trans h14, e15.trans h15, edf, ConLecheX86.Prove.Exit.kept_trans hkept ek⟩, ?_⟩
    rw [← SepProp.sepConj_assoc] at hany
    exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hany

theorem re_tail (hcv : InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t u : MachineData} {M : DataMem → Prop}
    {T : MachineState → Prop} {c : CInfoH} {kd hi : Nat}
    (hsp : u.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t u) (h14 : u.regs.r14 = t.regs.r14)
    (h15 : u.regs.r15 = t.regs.r15) (hdf : u.df = false) (hkept : Kept t u)
    (hal : u.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt D u.regs.rsp.toBitVec)
    (hst : Stat V x) (hacc : AccOK V x t.regs.r15.toBitVec t.regs.r14.toBitVec)
    (hdi : u.regs.rdi.toBitVec.toNat = x.cv.name) (hsi : u.regs.rsi.toBitVec = lpsAddr V x)
    (hdx : u.regs.rdx.toBitVec.toNat % 2 ^ 32 = kd) (hcx : u.regs.rcx.toBitVec.toNat % 2 ^ 32 = x.cv.type)
    (h8 : u.regs.r8.toBitVec.toNat % 2 ^ 32 = hi)
    (hlps : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps)
    (hname : x.cv.name < 2 ^ 32) (hty : x.cv.type < 2 ^ 32) (hnw0 : nw x.img.us x.cv.name = 0)
    (hq : quotAtHF2 x.st x.q x.cv = some (c, x.st)) (hccv : c.cv = x.cv)
    (hkind : ∀ (ws : List (BitVec 64)) (lim o sz : Nat), ws.getD o 0 = pack kd sz → sz < 2 ^ 32 →
      ws.getD (o + 2) 0 = pack x.cv.type hi → ws.getD (o + 3) 0 = u.regs.r9.toBitVec → KindAt ws lim o c)
    (hkc : ckOf c ≠ 4 ∧ ckOf c ≠ 6 ∧ ckOf c ≠ 3)
    (hmem : ∀ m, M m → m ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗ (Cells V x t.regs.r15.toBitVec t.regs.r14.toBitVec ∗ R))
    (hT : ∀ st, (installQuotC V).Outcome D x R ra t st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "env_install_cv") u M := by
  obtain ⟨b, ps, -, -, hdn, -⟩ := hit_parts hst.img.wf hst.hit
  obtain ⟨vn, hvn⟩ := re_name_node hdn
  have hnw := name_word_lt hst.img hvn
  have henv := hst.env
  have het := henv.et_le
  have hcap := (Nat.le_of_lt henv.ews_cap)
  have heb := henv.eb_geom
  have htop := hst.top_le
  have hbcap := hst.bw_cap
  have hlo : lpsOff V x ≤ x.d.bw.length := by
    have := hlps.1; unfold F1.Decl.lpsWords at this; omega
  have hWN : WrOK (t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.cv.name + 16)) 4 := hacc.1.nodes hst.img x.cv.name (.n vn) hvn
  obtain ⟨⟨hSw, hBw, -, -, -⟩, hVa, ⟨hEw, -, -, -⟩, ⟨-, -, hBlw⟩, hHr⟩ := hacc
  have h100 : 100 < x.hs.length := (hst.hok .stringOfByteArrayName).1
  have hP : quotAtHF2 x.st x.q x.cv = some (c, x.st) ∧ StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
      V.acc t.regs.r14.toBitVec x.vi ∧ Grow2 x.img x.img ∧ x.E.declared x.st c.cv.name = false ∧
      EnvRep x.st (EnvV.ofT x.E x.wk) x.img x.e :=
    ⟨hq, hst.img, hst.vok, hVa, Grow2.refl _, by rw [hccv]; exact re_undeclared henv hvn hnw0, henv⟩
  refine ConLecheX86.Prove.Env.InstallCv.exit_tail hcv (x := re_cvArgs V x) (R := re_rest V x t.regs.r14.toBitVec u.regs.rsp.toBitVec ∗ R)
    (ra := ra) (by decide) ?_ hal hdf ?_ ?_ (hstk.mono (by decide) (by decide)) ?_
  · intro m hm
    exact SepProp.Satisfies.mono (re_pre_ent (by rw [h15]) (by rw [h14]) hsi het hlo) (hmem m hm)
  · refine ⟨hdi, hname, Nat.le_of_lt hnw, by rw [re_y_hs]; omega, ?_, re_cnt_le hlps htop, ?_, ?_, ?_⟩
    · rw [re_y_hs, re_y_us]; exact re_lit_slots hst.img hst.wk hst.hok
    · rw [re_y_et, re_y_fr, List.length_drop]; have := henv.eb_geom; omega
    · rw [re_y_et, re_y_fr, List.length_drop]; omega
    · rw [re_ls_len]; omega
  · show RdOK u.regs.r15.toBitVec _ ∧ RdOK (u.regs.r14.toBitVec + 8192#64) _ ∧ WrOK (u.regs.r14.toBitVec + 704#64) 8 ∧
      RdOK (u.regs.r14.toBitVec + 1248#64) 8 ∧ WrOK (u.regs.r14.toBitVec + 1256#64) 8 ∧
      RdOK (u.regs.r14.toBitVec + 1264#64) 8 ∧ WrOK (InstallCv.top (re_cvArgs V x)) _ ∧ RdOK u.regs.rsi.toBitVec _ ∧
      WrOK (u.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.cv.name + 16)) 4
    rw [h14, h15, hsi, re_y_us, re_y_hs, re_y_top, re_y_fr, re_ls_len, List.length_drop]
    refine ⟨hBw, hHr, hSw.sub 704 8 (by omega), RdOK.of_wr (hSw.sub 1248 8 (by omega)), hSw.sub 1256 8 (by omega),
      RdOK.of_wr (hSw.sub 1264 8 (by omega)), hEw.sub _ _ (by omega), ?_, hWN⟩
    have hw : RdOK (lpsAddr V x) (8 * (x.d.bw.length - lpsOff V x)) :=
      hBlw.sub (8 * lpsOff V x) (8 * (x.d.bw.length - lpsOff V x)) (by omega)
    rw [show 4 * (2 * (x.d.bw.length - lpsOff V x)) = 8 * (x.d.bw.length - lpsOff V x) by omega]
    exact hw
  · intro m st _ ho
    exact hT st (re_out (u := { u with dmem := m }) hsp hsaved h14 h15 hkept hsi het hcap hlps htop hccv hname hty
      hdx hcx h8 hkind hkc hP ho)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem r_ctor {k : Nat} (hk : XInfixAt code k) (hQ : QuotCtorFact)
    (hcv : ConLecheX86.F2.Prove.Env.InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.Env.InstallQuot.cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) .ctor := by
  xenter hk
  obtain ⟨htop, hq⟩ := hpre
  have htop' := htop
  obtain ⟨hsp, hsaved, ⟨h14, h15, hdf, hkept⟩, hal, hdi, hst, hacc, hstk⟩ := htop'
  have hacc0 := hacc
  obtain ⟨⟨hSw, hBw, hT1, hT2, hT3⟩, hVa, ⟨hEw, hOw, hMw, hRw⟩, ⟨-, hDw, hBlw⟩, hHr⟩ := hacc
  have hr : x.r = .quotDecl x.q x.cv := by
    rcases hst.kind with h | ⟨h, -⟩
    · exact h
    · rw [hq] at h; cases h
  have hrcd := hst.rcd
  rw [hr, hq] at hrcd
  obtain ⟨hw0, ⟨hname, hlps, hty⟩, hw3⟩ := hrcd
  obtain ⟨b, ps, -, -, hdn, hdt⟩ := hit_parts hst.img.wf hst.hit
  obtain ⟨vn, hvn⟩ := re_name_node hdn
  have hty32 : x.cv.type < 2 ^ 32 :=
    re_live_lt hst.img.wf (ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [hdt]; rfl))
  have hnw := name_word_lt hst.img hvn
  have hjl := hst.jlt
  have hdg := hst.dgeom
  have hdiN : s.regs.rdi.toBitVec.toNat = x.d.db.toNat + 32 * x.j := by
    rw [hdi, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  delta Cells CellsAt StoreCells2 EnvCells F1.Decl.DeclCells at hmem ⊢
  rw [← h14] at hSw hVa hHr ⊢
  rw [← h15] at hBw ⊢
  obtain ⟨nm, hnm⟩ : ∃ n : Nat, x.cv.name = n := ⟨_, rfl⟩
  have hnw2 : nm + 5 < x.img.us.length := hnm ▸ hnw
  have hi1 : (s.regs.rdi.toBitVec + 8#64 - x.d.db).toNat = 8 * (4 * x.j + 1) := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha1 : RdOK (s.regs.rdi.toBitVec + 8#64) 4 := RdOK.within hDw (by rw [hi1]; omega)
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat = nm := by
    simp only [BitVec.toNat_setWidth]; rw [← hnm, ← hname]; omega
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_lo (a := x.d.db) (ws := x.d.dw) 8 (4 * x.j + 1) (by xent) hi1 (by omega)) ha1)) WrM.reg32 ?_
  xnorm
  xstep 2
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14, h15, hdf, hkept⟩, re_any_of (by xent) hm⟩
  have h11 : 11 < x.hs.length := (hst.hok .quotName).1
  have hi2 : (s.regs.rdi.toBitVec + 16#64 - x.d.db).toNat = 8 * (4 * x.j + 2) := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha2 : RdOK (s.regs.rdi.toBitVec + 16#64) 4 := RdOK.within hDw (by rw [hi2]; omega)
  have hi12 : (s.regs.rdi.toBitVec + 12#64 - x.d.db).toNat = 8 * (4 * x.j + 1) + 4 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha12 : RdOK (s.regs.rdi.toBitVec + 12#64) 4 := RdOK.within hDw (by rw [hi12]; omega)
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_lo (a := x.d.db) (ws := x.d.dw) 16 (4 * x.j + 2) (by xent) hi2 (by omega)) ha2)) WrM.reg32 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (LitRes.rd_slot (hs := x.hs) (S := s.regs.r14.toBitVec) 8236 11 (by xent) h11 rfl (by decide))
    (LitRes.acc_slot 8236 11 hHr h11 rfl (by decide)))) WrM.reg32 ?_
  xstep 4
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_hi (a := x.d.db) (ws := x.d.dw) 12 (4 * x.j + 1) (by xent) hi12 (by omega)) ha12)) WrM.reg32 ?_
  xnorm
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_lo (a := x.d.db) (ws := x.d.dw) 8 (4 * x.j + 1) (by xent) hi1 (by omega)) ha1)) WrM.reg32 ?_
  xnorm
  xrun hk
  have hc0 : x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
      (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat + 4) 0#32 = 0#32 := by assumption
  rw [hA, ← hnm] at hc0
  have hnw0 := re_nw0 hc0
  have hname32 : x.cv.name < 2 ^ 32 := by rw [← hname]; exact Nat.mod_lt _ (by decide)
  have hhit := hst.hit
  rw [hq] at hhit
  have hqa : quotAtHF2 x.st x.q x.cv = some (.ctorInfo x.cv 2 1 (x.wk.get .quotName), x.st) := by
    rw [hq]; exact hQ hst.img hst.wk hhit
  obtain ⟨vq, hvq⟩ := re_name_node (hst.wk .quotName)
  have hqn32 : x.wk.get .quotName < 2 ^ 32 := re_node_lt hst.img.wf hvq
  have hH11 : (x.hs.getD 11 0#32).toNat = x.wk.get .quotName := (hst.hok .quotName).2
  refine re_tail hcv (c := .ctorInfo x.cv 2 1 (x.wk.get .quotName)) (kd := 5) (hi := x.wk.get .quotName)
    (hkc := ⟨(by decide : (5 : Nat) ≠ 4), (by decide : (5 : Nat) ≠ 6), (by decide : (5 : Nat) ≠ 3)⟩)
    hsp hsaved h14 h15 hdf hkept hal hstk hst hacc0 ?_ ?_ ?_ ?_ ?_ hlps hname32 hty32 hnw0 hqa rfl ?_ ?_
    (fun st h => Or.inl h)
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat = _
    rw [hA, hnm]
  · show x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64 >>> 32)) * 8#64 = x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.j + 1) 0#64).toNat / 2 ^ 32))
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have := (x.d.dw.getD (4 * x.j + 1) 0#64).isLt
    omega
  · rfl
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 2) 0#64))).toNat % 2 ^ 32 = _
    simp only [BitVec.toNat_setWidth]
    rw [hty, Nat.mod_eq_of_lt hty32, Nat.mod_eq_of_lt (Nat.lt_trans hty32 (by decide)), Nat.mod_eq_of_lt hty32]
  · show (BitVec.setWidth 64 (x.hs.getD 11 0#32)).toNat % 2 ^ 32 = _
    rw [BitVec.toNat_setWidth, hH11]; omega
  · intro ws lim o sz h0 hsz h2 h3
    exact kindAt_ctor x.cv 2 1 (x.wk.get .quotName) h0 h2 (h3.trans rfl) (by decide) hsz hty32 hqn32 (by decide)
      (by decide) (by decide) rfl
  · intro m hm
    rw [h14, h15] at hm
    exact hm
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem r_sound {k : Nat} (hk : XInfixAt code k) (hQ : QuotSoundFact)
    (hcv : ConLecheX86.F2.Prove.Env.InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.Env.InstallQuot.cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) .sound := by
  xenter hk
  obtain ⟨htop, hq⟩ := hpre
  have htop' := htop
  obtain ⟨hsp, hsaved, ⟨h14, h15, hdf, hkept⟩, hal, hdi, hst, hacc, hstk⟩ := htop'
  have hacc0 := hacc
  obtain ⟨⟨hSw, hBw, hT1, hT2, hT3⟩, hVa, ⟨hEw, hOw, hMw, hRw⟩, ⟨-, hDw, hBlw⟩, hHr⟩ := hacc
  obtain ⟨hname, hlps, hty⟩ : F1.Decl.CVAt x.d.bw x.d.top (x.d.dw.getD (4 * x.j + 1) 0#64)
      (x.d.dw.getD (4 * x.j + 2) 0#64).toNat x.cv := by
    have hrcd := hst.rcd
    rcases hst.kind with h | ⟨-, h⟩
    · rw [h] at hrcd
      obtain ⟨-, hc, -⟩ := hrcd
      exact hc
    · rw [h] at hrcd
      obtain ⟨-, hc, -⟩ := hrcd
      exact hc
  obtain ⟨b, ps, -, -, hdn, hdt⟩ := hit_parts hst.img.wf hst.hit
  obtain ⟨vn, hvn⟩ := re_name_node hdn
  have hty32 : x.cv.type < 2 ^ 32 :=
    re_live_lt hst.img.wf (ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [hdt]; rfl))
  have hnw := name_word_lt hst.img hvn
  have hjl := hst.jlt
  have hdg := hst.dgeom
  have hdiN : s.regs.rdi.toBitVec.toNat = x.d.db.toNat + 32 * x.j := by
    rw [hdi, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  delta Cells CellsAt StoreCells2 EnvCells F1.Decl.DeclCells at hmem ⊢
  rw [← h14] at hSw hVa hHr ⊢
  rw [← h15] at hBw ⊢
  obtain ⟨nm, hnm⟩ : ∃ n : Nat, x.cv.name = n := ⟨_, rfl⟩
  have hnw2 : nm + 5 < x.img.us.length := hnm ▸ hnw
  have hi1 : (s.regs.rdi.toBitVec + 8#64 - x.d.db).toNat = 8 * (4 * x.j + 1) := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha1 : RdOK (s.regs.rdi.toBitVec + 8#64) 4 := RdOK.within hDw (by rw [hi1]; omega)
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat = nm := by
    simp only [BitVec.toNat_setWidth]; rw [← hnm, ← hname]; omega
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_lo (a := x.d.db) (ws := x.d.dw) 8 (4 * x.j + 1) (by xent) hi1 (by omega)) ha1)) WrM.reg32 ?_
  xnorm
  xstep 2
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14, h15, hdf, hkept⟩, re_any_of (by xent) hm⟩
  have h11 : 11 < x.hs.length := (hst.hok .quotName).1
  have hi2 : (s.regs.rdi.toBitVec + 16#64 - x.d.db).toNat = 8 * (4 * x.j + 2) := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha2 : RdOK (s.regs.rdi.toBitVec + 16#64) 4 := RdOK.within hDw (by rw [hi2]; omega)
  have hi12 : (s.regs.rdi.toBitVec + 12#64 - x.d.db).toNat = 8 * (4 * x.j + 1) + 4 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha12 : RdOK (s.regs.rdi.toBitVec + 12#64) 4 := RdOK.within hDw (by rw [hi12]; omega)
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_lo (a := x.d.db) (ws := x.d.dw) 16 (4 * x.j + 2) (by xent) hi2 (by omega)) ha2)) WrM.reg32 ?_
  xnorm
  xstep 3
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_hi (a := x.d.db) (ws := x.d.dw) 12 (4 * x.j + 1) (by xent) hi12 (by omega)) ha12)) WrM.reg32 ?_
  xnorm
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_lo (a := x.d.db) (ws := x.d.dw) 8 (4 * x.j + 1) (by xent) hi1 (by omega)) ha1)) WrM.reg32 ?_
  xnorm
  xrun hk
  have hc0 : x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
      (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat + 4) 0#32 = 0#32 := by assumption
  rw [hA, ← hnm] at hc0
  have hnw0 := re_nw0 hc0
  have hname32 : x.cv.name < 2 ^ 32 := by rw [← hname]; exact Nat.mod_lt _ (by decide)
  have hhit := hst.hit
  rw [hq] at hhit
  have hqa : quotAtHF2 x.st x.q x.cv = some (.axiomInfo x.cv, x.st) := by
    rw [hq]; exact hQ hst.img hhit
  refine re_tail hcv (c := .axiomInfo x.cv) (kd := 1) (hi := 0)
    (hkc := ⟨(by decide : (1 : Nat) ≠ 4), (by decide : (1 : Nat) ≠ 6), (by decide : (1 : Nat) ≠ 3)⟩)
    hsp hsaved h14 h15 hdf hkept hal hstk hst hacc0 ?_ ?_ ?_ ?_ ?_ hlps hname32 hty32 hnw0 hqa rfl ?_ ?_
    (fun st h => Or.inl h)
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat = _
    rw [hA, hnm]
  · show x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64 >>> 32)) * 8#64 = x.d.bb + BitVec.ofNat 64 (8 * ((x.d.dw.getD (4 * x.j + 1) 0#64).toNat / 2 ^ 32))
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have := (x.d.dw.getD (4 * x.j + 1) 0#64).isLt
    omega
  · rfl
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 2) 0#64))).toNat % 2 ^ 32 = _
    simp only [BitVec.toNat_setWidth]
    rw [hty, Nat.mod_eq_of_lt hty32, Nat.mod_eq_of_lt (Nat.lt_trans hty32 (by decide)), Nat.mod_eq_of_lt hty32]
  · first
      | rfl
      | (simp only [BitVec.xor_self, BitVec.toNat_setWidth, BitVec.toNat_zero, BitVec.toNat_ofNat]; done)
  · intro ws lim o sz h0 hsz _ _
    exact kindAt_axiom x.cv h0 (by decide) hsz (by decide)
  · intro m hm
    rw [h14, h15] at hm
    exact hm

end ConLecheX86.F2.Prove.Env.InstallQuot
