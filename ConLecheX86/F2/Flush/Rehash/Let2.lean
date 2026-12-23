import ConLecheX86.F2.Flush.Rehash.Fix2
import ConLecheX86.F2.Flush.Rehash.Put2
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- The three children of a let, from the units that the text reads: live nodes below it. -/
theorem let_facts {st : Store} {us : List (BitVec 32)} {h : Nat} {ent : Entry} (hwf : st.WF2)
    (hent : st.nodes[h]? = some ent) (hl : ent.node.isLet = true) (hf : FieldsOK2 us h ent.node) :
    ∃ a b c : Nat, ent.node = .e (.letE a b c) ∧ a < h ∧ b < h ∧ c < h ∧
      us.getD (h + 2) 0#32 = BitVec.ofNat 32 a ∧ us.getD (h + 3) 0#32 = BitVec.ofNat 32 b ∧
      us.getD (h + 6) 0#32 = BitVec.ofNat 32 c ∧ u64At us (h + 2) = genW1 ent.node ∧ u64At us (h + 6) = genW3 ent.node ∧
      ∃ n, st.node? (max (max a b) c) = some n := by
  have hk := fvrKids_of_node hwf.toWF hent
  have hh : h < 2 ^ 32 := by
    have h1 := (hwf.span h ent hent).2
    have h2 := hwf.top_le
    have h3 := hwf.cap_le
    have h4 := Node.units_pos ent.node
    simp only [Handle] at *
    omega
  cases hv : ent.node with
  | e e =>
    rw [hv] at hl hf hk
    cases e with
    | letE a b c =>
      obtain ⟨⟨ha, da⟩, ⟨hb, db⟩, ⟨hc, dc⟩⟩ := hk
      obtain ⟨h1, h2⟩ := hf
      have ha' : a < h := ha
      have hb' : b < h := hb
      have hc' : c < h := hc
      obtain ⟨u2, u3⟩ := u64At_pack h1 (by omega) (by omega)
      obtain ⟨u6, -⟩ := u64At_pack h2 (by omega) (by decide)
      refine ⟨a, b, c, rfl, ha', hb', hc', u2, u3, u6, h1, h2, ?_⟩
      have key : ∀ y : Nat, (y = a ∨ y = b ∨ y = c) → ∃ n, st.node? y = some n := by
        rintro y (rfl | rfl | rfl)
        · obtain ⟨w, hw⟩ := live_of_decodeE da; exact ⟨_, hw⟩
        · obtain ⟨w, hw⟩ := live_of_decodeE db; exact ⟨_, hw⟩
        · obtain ⟨w, hw⟩ := live_of_decodeE dc; exact ⟨_, hw⟩
      exact key _ (by omega)
    | _ => cases hl
  | _ => rw [hv] at hl; cases hl

/-- The largest of the three children, as the text computes it (two `cmpl` with `cmovbl`). -/
theorem max3_reg {a b c h : Nat} {ua ub : BitVec 32} {w : BitVec 64} (ha : a < h) (hb : b < h) (hc : c < h)
    (hh : h < 2 ^ 32) (h1 : ua = BitVec.ofNat 32 a) (h2 : ub = BitVec.ofNat 32 b) (h3 : BitVec.setWidth 32 w = BitVec.ofNat 32 c) :
    (BitVec.setWidth 64 (if (if ua.ult ub = true then ub else ua).ult (BitVec.setWidth 32 w) = true
      then BitVec.setWidth 32 w else (if ua.ult ub = true then ub else ua))).toNat = max (max a b) c := by
  have e1 : ua.toNat = a := by rw [h1, BitVec.toNat_ofNat]; omega
  have e2 : ub.toNat = b := by rw [h2, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.setWidth 32 w).toNat = c := by rw [h3, BitVec.toNat_ofNat]; omega
  have e4 : (if ua.ult ub = true then ub else ua).toNat = max a b := by
    rw [BitVec.ult_eq_decide, e1, e2]
    simp only [decide_eq_true_eq]
    split
    · rw [e2]; omega
    · rw [e1]; omega
  rw [BitVec.toNat_setWidth, BitVec.ult_eq_decide, e3, e4]
  simp only [decide_eq_true_eq]
  split
  · rw [e3]; omega
  · rw [e4]; omega

/-- `andl $-2`: rounding down to an even number. -/
theorem and_m2_32 (y : BitVec 32) : (y &&& 4294967294#32).toNat = 2 * (y.toNat / 2) := by
  rw [BitVec.toNat_and, show (4294967294#32).toNat = (2 ^ 31 - 1) <<< 1 by decide, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  omega

/-- **The text's test is `LetBehind`.** `T` is the youngest child's tag byte, `y` its handle, `r` holds the let's own. -/
theorem let_test {st : Store} {us : List (BitVec 32)} {h a b c : Nat} {n : Node} {Y r : BitVec 64} (hwf : st.WF2)
    {T : BitVec 32} (hT : T.toNat = tagOf n) (hn : st.node? (max (max a b) c) = some n) (hy : max (max a b) c < h)
    (hh : h < 2 ^ 32) (hY : Y.toNat = max (max a b) c) (hr : r.toNat = h) :
    (T = 8#32 → ((BitVec.setWidth 32 Y + 8#32 = BitVec.setWidth 32 r) ↔ LetBehind st h (.e (.letE a b c)))) ∧
    (T ≠ 8#32 → (2#32).ult (T - 5#32) = true → ¬ LetBehind st h (.e (.letE a b c))) ∧
    (T ≠ 8#32 → (2#32).ult (T - 5#32) = false →
      ((BitVec.setWidth 32 Y + 4#32 &&& 4294967294#32 = BitVec.setWidth 32 r) ↔ LetBehind st h (.e (.letE a b c)))) := by
  have hrr : (BitVec.setWidth 32 r).toNat = h := by rw [BitVec.toNat_setWidth, hr]; omega
  have hYY : (BitVec.setWidth 32 Y).toNat = max (max a b) c := by rw [BitVec.toNat_setWidth, hY]; omega
  have hiff : LetBehind st h (.e (.letE a b c)) ↔ (n.small = true ∨ n.isLet = true) ∧
      h = max (max a b) c + n.units + (max (max a b) c + n.units) % 2 := by
    constructor
    · rintro ⟨a', b', c', n', he, hn', hk, hx⟩
      cases he
      rw [hn] at hn'
      cases hn'
      exact ⟨hk, hx⟩
    · rintro ⟨hk, hx⟩
      exact ⟨a, b, c, n, rfl, hn, hk, hx⟩
  have hTlt := T.isLt
  refine ⟨fun h8 => ?_, fun h8 hu => ?_, fun h8 hu => ?_⟩
  · have ht : tagOf n = 8 := by rw [← hT, h8]; rfl
    have hl := isLet_of_tag ht
    have hu8 : n.units = 8 := by
      cases n with
      | e e => cases e <;> first | rfl | cases hl
      | _ => cases hl
    have hpar : max (max a b) c % 2 = 0 := by
      obtain ⟨ent, hent, hen⟩ := node?_eq_some hn
      refine hwf.parity _ ent hent ?_
      rw [hen]
      cases n with
      | e e => cases e <;> first | rfl | cases hl
      | _ => cases hl
    rw [hiff, hu8]
    constructor
    · intro he
      have hx := congrArg BitVec.toNat he
      rw [BitVec.toNat_add, hYY, hrr, show (8#32).toNat = 8 from rfl] at hx
      exact ⟨Or.inr hl, by omega⟩
    · rintro ⟨-, hx⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hYY, hrr, show (8#32).toNat = 8 from rfl]
      omega
  · have h8' : tagOf n ≠ 8 := fun e => h8 (BitVec.eq_of_toNat_eq (by rw [hT, e]; rfl))
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub, hT, show (2#32).toNat = 2 from rfl,
      show (5#32).toNat = 5 from rfl] at hu
    rw [hT] at hTlt
    rw [hiff]
    rintro ⟨hk | hk, -⟩
    · rcases tag_of_small hk with h5 | h5 | h5 <;> rw [h5] at hu <;> omega
    · rw [notLet_of_tag h8'] at hk; cases hk
  · have h8' : tagOf n ≠ 8 := fun e => h8 (BitVec.eq_of_toNat_eq (by rw [hT, e]; rfl))
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_sub, hT, show (2#32).toNat = 2 from rfl,
      show (5#32).toNat = 5 from rfl] at hu
    rw [hT] at hTlt
    have hs : n.small = true := small_of_tag (by omega)
    rw [hiff, units_small hs]
    constructor
    · intro he
      have hx := congrArg BitVec.toNat he
      rw [and_m2_32, BitVec.toNat_add, hYY, hrr, show (4#32).toNat = 4 from rfl] at hx
      exact ⟨Or.inl hs, by omega⟩
    · rintro ⟨-, hx⟩
      apply BitVec.eq_of_toNat_eq
      rw [and_m2_32, BitVec.toNat_add, hYY, hrr, show (4#32).toNat = 4 from rfl]
      omega

/-- **A let that stands right behind its youngest child passes the invariant**: no table takes it. -/
theorem ScanInv2.step_let {st : Store} {sb i : Nat} {ent : Entry} {img0 img : StoreImg2} {g0 g : GenImg}
    (hs : ScanInv2 st sb i (i + 8) img0 img g0 g) (hwf : st.WF2) (hA : ArenaOK2 st img0.us)
    (hP : st.nodes[i]? = some ent) (hsz : ent.node.units = 8) (hb : LetBehind st i ent.node)
    (hw1 : u64At img.us (i + 2) = genW1 ent.node) (hw3 : u64At img.us (i + 6) = genW3 ent.node) :
    ScanInv2 st sb (i + 8) (i + 8) img0 img g0 g := by
  have hnone : (cutTo st i).node? i = none := by
    simp [cutTo, ConLecheX86.Link.restrict_node?]
  have hagree : ∀ q : Nat, q ≠ i → (cutTo st (i + 8)).node? q = (cutTo st i).node? q :=
    fun q hq => cutTo_step_node?2 hwf hP hsz q hq
  have hat : (cutTo st (i + 8)).node? i = some ent.node := by
    unfold ConLecheX86.Model.Store.node?
    rw [cutTo_step_at (by omega) hP]
    rfl
  have hsame : ∀ v, (cutTo st (i + 8)).node? i = some v → v = ent.node := by
    intro v hv
    rw [hat] at hv
    exact (Option.some.inj hv).symm
  have hlb := letBehindB_iff.mpr hb
  obtain ⟨a, b, c, n, hv, hn, hk, he⟩ := hb
  have hcut : LetBehind (cutTo st (i + 8)) i ent.node := by
    refine ⟨a, b, c, n, hv, ?_, hk, he⟩
    have hu := Node.units_pos n
    rw [cutTo_node?, if_pos (by ((try simp only [Handle] at *); omega))]
    exact hn
  have hka : keyApp ent.node = none := by rw [hv]; rfl
  have hkl : keyLam ent.node = none := by rw [hv]; rfl
  have hkp : keyPi ent.node = none := by rw [hv]; rfl
  refine ScanInv2.step_tabled hs hwf hA hP hsz rfl rfl rfl rfl
    (hs.tables.tapp.grow hagree hnone
      (fun v h => Or.inl (by rw [hsame v h]; exact ConLecheX86.Hand.Prove.Store.HomeRange.keyAppL_none hka)))
    (hs.tables.tlam.grow hagree hnone (fun v h => Or.inl (by rw [hsame v h]; exact hkl)))
    (hs.tables.tpi.grow hagree hnone (fun v h => Or.inl (by rw [hsame v h]; exact hkp)))
    (GenOKx.grow hs.tables.tgen hagree hnone (fun v h => Or.inr (by rw [hsame v h]; exact hcut)))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => ⟨hw1, fun _ => hw3⟩)
    (fun h => by rw [hv] at h; cases h) (fun n h _ => by rw [hv] at h; cases h) (by rw [hv]; trivial) ?_
  exact
    { count_app := by rw [hs.room.count_app, enterCount_other hwf hP hsz hka]
      count_lam := by rw [hs.room.count_lam, enterCount_other hwf hP hsz hkl]
      count_pi := by rw [hs.room.count_pi, enterCount_other hwf hP hsz hkp]
      count_gen := by rw [hs.room.count_gen, genEnterCount_other hwf hP hsz (Or.inr hlb)]
      limit_app := hs.room.limit_app
      limit_lam := hs.room.limit_lam
      limit_pi := hs.room.limit_pi
      limit_gen := hs.room.limit_gen }

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The let arm**. -/
theorem r_let {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.letk img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, hlet⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP⟩, hG⟩ := hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hu8 : entv.node.units = 8 := by
    rw [hnodev]; cases v <;> first | (rename_i e; cases e <;> first | rfl | cases hlet) | cases hlet
  have hspan0 := (hok.1.wf2.span h entv hentv).2
  rw [hu8] at hspan0
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < img.us.length := by rw [hrdi]; ((try simp only [Handle] at *); omega)
  have hj3 : s.regs.rdi.toBitVec.toNat + 3 < img.us.length := by rw [hrdi]; ((try simp only [Handle] at *); omega)
  have hj6 : s.regs.rdi.toBitVec.toNat + 6 < img.us.length := by rw [hrdi]; ((try simp only [Handle] at *); omega)
  have hj7 : s.regs.rdi.toBitVec.toNat + 7 < img.us.length := by rw [hrdi]; ((try simp only [Handle] at *); omega)
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have hh32 : h < 2 ^ 32 := by ((try simp only [Handle] at *); omega)
  have hfields : FieldsOK2 img.us h entv.node := (hinv.arena_at entv hentv).2
  obtain ⟨a, b, c, hva, ha, hb, hc, hua, hub, huc, hw1, hw3, n, hn⟩ :=
    let_facts hok.1.wf2 hentv (by rw [hnodev]; exact hlet) hfields
  have hylt : max (max a b) c < h := by omega
  simp only [cutCells2, StoreCells2]
  xstep 9
  generalize hY : BitVec.setWidth 64 (if BitVec.ult (if
      (img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).ult (img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) = true
      then img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 else img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)
      (BitVec.setWidth 32 (img.us.getD (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32 ++
        img.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32)) = true
      then BitVec.setWidth 32 (img.us.getD (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32 ++
        img.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32)
      else (if (img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).ult (img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) = true
      then img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 else img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) = Y
  have hYn : Y.toNat = max (max a b) c := by
    rw [← hY]
    refine max3_reg ha hb hc hh32 (by rw [hrdi]; exact hua) (by rw [hrdi]; exact hub) ?_
    rw [hrdi, ← huc]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add]
    have := (img.us.getD (h + 6) 0#32).isLt
    omega
  clear hY
  have hYl : Y.toNat < img.us.length := by rw [hYn]; ((try simp only [Handle] at *); omega)
  have hylen : max (max a b) c < x.P := by omega
  have hT : (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD Y.toNat 0#32))).toNat = tagOf n := by
    obtain ⟨en, hen, hnn⟩ := node?_eq_some hn
    have hce : (cutTo x.st h).nodes[(max (max a b) c : Nat)]? = some en := by
      simp only [cutTo, ConLecheX86.Link.restrict_nodes]
      rw [if_pos (by simpa using hylt)]
      exact hen
    have hd := (hinv.arena_ok.node _ en hce).1.tag
    rw [hnn] at hd
    rw [hYn, ← hd, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    show _ = (BitVec.setWidth 64 (img.us.getD (max (max a b) c) 0)).toNat / 2 ^ 0 % 2 ^ 8
    rw [BitVec.toNat_setWidth]
    have := (img.us.getD (max (max a b) c) 0#32).isLt
    show _ = (img.us.getD (max (max a b) c) 0#32).toNat % 2 ^ 64 / 2 ^ 0 % 2 ^ 8
    omega
  obtain ⟨t8, tn, ts⟩ := let_test (us := img.us) hok.1.wf2 hT hn hylt hh32 hYn hrdi
  have hvl : v = .e (.letE a b c) := by rw [← hnodev]; exact hva
  rw [← hvl] at t8 tn ts
  have hinv8 : ScanInv2 x.st x.sb h (h + 8) x.img img x.g g :=
    ScanInv2.widen_k3 hinv hok.1.wf2 hentv (by rw [hva]; rfl)
  have hrest : Tiles2 x.st x.img.us (h + 8) x.P := by
    have := Tiles2.at_node htiles hlt hentv
    rwa [hu8] at this
  have hpass : LetBehind x.st h v → ScanInv2 x.st x.sb (h + 8) (h + 8) x.img img x.g g := fun hb =>
    ScanInv2.step_let hinv8 hok.1.wf2 hok.1.arena hentv hu8 (by rw [hnodev]; exact hb) hw1 hw3
  have hfixed : genFixed v = true := by rw [hvl]; rfl
  have hw3' : img.us.getD (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32 ++ img.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32
      = genW3 v := by rw [hrdi, ← hnodev]; exact hw3
  have hu8' : v.units = 8 := by rw [← hnodev]; exact hu8
  xrun hk
  ·
    rename_i h1 h2
    have hno := tn (beq_eq_false_iff_ne.mp h1) h2
    xcut (Cut2.fix img g h 8 v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv8, ⟨hv, letBehindB_false.mpr hno⟩, hu8', hlt, ⟨hw3', hnrc, (by first | rfl | decide | simp), hfixed⟩⟩
    · simp only [cutCells2, StoreCells2]
      xsep hm
    · exact room_lt (by omega)
  ·
    rename_i h1 h2
    xcut (Cut2.next img g h 8)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hpass ((t8 h1).mp h2), hrest, (by decide), (by first | rfl | decide | simp), hlt⟩
    · simp only [cutCells2, StoreCells2]
      xsep hm
    · exact next_lt_room (by omega) (Tiles2.le hrest)
  · rename_i h1 h2
    have hno := fun hb => (beq_eq_false_iff_ne.mp h2) ((t8 h1).mpr hb)
    xcut (Cut2.fix img g h 8 v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv8, ⟨hv, letBehindB_false.mpr hno⟩, hu8', hlt, ⟨hw3', hnrc, (by first | rfl | decide | simp), hfixed⟩⟩
    · simp only [cutCells2, StoreCells2]
      xsep hm
    · exact room_lt (by omega)
  ·
    rename_i h1 h2 _ h3
    xcut (Cut2.next img g h 8)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hpass ((ts (beq_eq_false_iff_ne.mp h1) h2).mp h3), hrest, (by decide), (by first | rfl | decide | simp), hlt⟩
    · simp only [cutCells2, StoreCells2]
      xsep hm
    · exact next_lt_room (by omega) (Tiles2.le hrest)
  · rename_i h1 h2 _ h3
    have hno := fun hb => (beq_eq_false_iff_ne.mp h3) ((ts (beq_eq_false_iff_ne.mp h1) h2).mpr hb)
    xcut (Cut2.fix img g h 8 v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv8, ⟨hv, letBehindB_false.mpr hno⟩, hu8', hlt, ⟨hw3', hnrc, (by first | rfl | decide | simp), hfixed⟩⟩
    · simp only [cutCells2, StoreCells2]
      xsep hm
    · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
