import ConLecheX86.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.Prove.F11.Drv.ROCoh

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.CheckBlock

/-! ## The members' relation -/

/-- The reduced members: each is the original with only `cvT.type` changed. -/
abbrev RMRel (ms v : List MemberShape) : Prop :=
  cbForall₂ (fun m m' => ∃ ty, m' = { m with cvT := { m.cvT with type := ty } }) ms v

theorem rmrel_length {ms v : List MemberShape} (h : RMRel ms v) : v.length = ms.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem rmrel_getElem? {ms v : List MemberShape} (h : RMRel ms v) (i : Nat) (hi : i < ms.length) :
    v[i]? = some { ms[i] with cvT := { ms[i].cvT with type := (v.getD i default).cvT.type } } := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons a b as bs hab _ ih =>
    cases i with
    | zero =>
      obtain ⟨ty, rfl⟩ := hab
      rfl
    | succ i =>
      have hi' : i < as.length := by simpa using hi
      simp only [List.getElem?_cons_succ, List.getElem_cons_succ, List.getD_cons_succ]
      exact ih i hi'

theorem rmrel_mem {ms v : List MemberShape} (h : RMRel ms v) {m' : MemberShape} (hm : m' ∈ v) :
    ∃ m ∈ ms, m' = { m with cvT := { m.cvT with type := m'.cvT.type } } := by
  induction h with
  | nil => simp at hm
  | @cons a b as bs hab _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨ty, rfl⟩ := hab
      exact ⟨a, List.mem_cons_self .., rfl⟩
    · obtain ⟨m, hm', he⟩ := ih hm
      exact ⟨m, List.mem_cons_of_mem _ hm', he⟩

theorem rmrel_lps {p : BlockShape} {v : List MemberShape} (h : RMRel p.members v) :
    ({ p with members := v } : BlockShape).lps = p.lps := by
  unfold BlockShape.lps
  dsimp only
  generalize p.members = ms at h ⊢
  cases h with
  | nil => rfl
  | cons hab _ => obtain ⟨ty, rfl⟩ := hab; rfl

theorem rmrel_k {p : BlockShape} {v : List MemberShape} (h : RMRel p.members v) :
    ({ p with members := v } : BlockShape).k = p.k := by
  show v.length = p.members.length
  exact rmrel_length h

/-! ## Records in the chunks, in more chunks -/

theorem InRO.mono {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {a : BitVec 64} {ws : List (BitVec 64)} (h : InRO R a ws) :
    InRO R' a ws := by
  obtain ⟨c, hc, o, h1, h2, h3⟩ := h
  exact ⟨c, hR c hc, o, h1, h2, h3⟩

theorem InRO.mono_append {R : RO} (R1 : RO) {a : BitVec 64} {ws : List (BitVec 64)} (h : InRO R a ws) :
    InRO (R1 ++ R) a ws :=
  InRO.mono (fun _ hc => List.mem_append_right _ hc) h

theorem InRO.cons {R : RO} (c : BitVec 64 × List (BitVec 64)) {a : BitVec 64} {ws : List (BitVec 64)}
    (h : InRO R a ws) : InRO (c :: R) a ws :=
  InRO.mono (fun _ hc => List.mem_cons_of_mem _ hc) h

theorem InRO.head (R : RO) (a : BitVec 64) (ws : List (BitVec 64)) : InRO ((a, ws) :: R) a ws :=
  ⟨(a, ws), List.mem_cons_self .., 0, by simp, by simp, by simp⟩

theorem InRO.sub {R : RO} {a : BitVec 64} {ws : List (BitVec 64)} (h : InRO R a ws) (o L : Nat)
    (hl : o + L ≤ ws.length) : InRO R (a + BitVec.ofNat 64 (8 * o)) ((ws.drop o).take L) := by
  obtain ⟨c, hc, o', ha, hlen, hrec⟩ := h
  have hL : ((ws.drop o).take L).length = L := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨c, hc, o' + o, ?_, ?_, ?_⟩
  · rw [ha, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    omega
  · rw [hL]; omega
  · rw [hL]
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hj : j < L
    · simp only [hj, ite_true]
      have hjw : o + j < ws.length := by omega
      have h2 : ws[o + j]? = ((c.2.drop o').take ws.length)[o + j]? := by rw [← hrec]
      rw [h2]
      simp only [List.getElem?_take, List.getElem?_drop, hjw, ite_true]
      congr 1
      omega
    · simp only [hj, ite_false]

theorem LpsIn.mono {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {L : BitVec 64} {lps : List Handle} (h : LpsIn R L lps) :
    LpsIn R' L lps := by
  obtain ⟨lw, h1, h2⟩ := h
  exact ⟨lw, InRO.mono hR h1, h2⟩

theorem CsIn.mono {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {b : Blk} {a : BitVec 64} {c : CValH × Nat}
    (h : G2.CsIn R b a c) : G2.CsIn R' b a c := by
  obtain ⟨cw, h1, h2⟩ := h
  exact ⟨cw, InRO.mono hR h1, h2⟩

/-! ## The MS words of a member -/

/-- The body of `G2.MsIn` on given words `e`. -/
def MsW (R : RO) (b : Blk) (cs : BitVec 64) (e : List (BitVec 64)) (ms : MemberShape) : Prop :=
  e.length = 5 ∧ (lo32 e 0).toNat = ms.cvT.name ∧ (hi32 e 0).toNat = ms.cvT.type ∧
    (lo32 e 1).toNat = ms.declared.type ∧ (hi32 e 1).toNat = ms.nIdx ∧ (hi32 e 2).toNat = ms.ctors.length ∧
    b.LpsL (e.getD 3 0#64) ms.cvT.lps ∧
    ∀ j (hj : j < ms.ctors.length),
      G2.CsIn R b (cs + BitVec.ofNat 64 (24 * (lo32 e 2).toNat) + BitVec.ofNat 64 (24 * j)) ms.ctors[j]

theorem getD_take_drop5 (l : List (BitVec 64)) (n j L : Nat) (h : j < L) :
    ((l.drop n).take L).getD j 0#64 = l.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true, List.getElem?_drop]

theorem addr40 (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (8 * (5 * i)) = a + BitVec.ofNat 64 (40 * i) := by
  rw [show 8 * (5 * i) = 40 * i by omega]

theorem ms_words {R : RO} {b : Blk} {p : BlockShape} {hdr mw : List (BitVec 64)}
    (hS : G2.ShapeHdr R b p hdr) (hIm : InRO R (G2.shMembers hdr) mw) (hml : mw.length = 5 * p.k)
    (hc : ROCoh R) (i : Nat) (hi : i < p.members.length) :
    MsW R b (G2.shCtors hdr) ((mw.drop (5 * i)).take 5) p.members[i] := by
  obtain ⟨e, hIe, hrest⟩ := hS.2.2.2.2.2.2 i hi
  have hk : p.k = p.members.length := rfl
  have hsub := InRO.sub hIm (5 * i) 5 (by omega)
  rw [addr40] at hsub
  have hl5 : e.length = 5 := hrest.1
  have he : e = (mw.drop (5 * i)).take 5 :=
    hc _ _ _ hIe hsub (by rw [hl5, List.length_take, List.length_drop]; omega)
  subst he
  exact hrest

/-! ## The reduced SHAPE -/

theorem shape_transfer {R : RO} {b : Blk} {p : BlockShape} {hdr mw hdr' mw' : List (BitVec 64)}
    {v : List MemberShape} {rt : BitVec 64}
    (hS : G2.ShapeHdr R b p hdr) (hIm : InRO R (G2.shMembers hdr) mw) (hml : mw.length = 5 * p.k)
    (hc : ROCoh R) (hrel : RMRel p.members v)
    (hl9 : hdr'.length = 9) (h6 : hdr'.getD 6 0#64 = rt + 72#64)
    (hj : ∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64)
    (hml' : mw'.length = 5 * p.k) (hjm : ∀ j, j % 5 ≠ 0 → mw'.getD j 0#64 = mw.getD j 0#64)
    (hlo : ∀ i, i < p.k → lo32 mw' (5 * i) = lo32 mw (5 * i) ∧
      (hi32 mw' (5 * i)).toNat = (v.getD i default).cvT.type) :
    G2.ShapeHdr ((rt, hdr') :: (rt + 72#64, mw') :: R) b { p with members := v } hdr' := by
  have hsub : ∀ c ∈ R, c ∈ (rt, hdr') :: (rt + 72#64, mw') :: R :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  obtain ⟨-, hK, hNP, hRS, hLg, hLps, -⟩ := id hS
  have hvl := rmrel_length hrel
  have hk : p.k = p.members.length := rfl
  refine ⟨hl9, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (BitVec.setWidth 32 (hdr'.getD 0 0#64)).toNat = v.length
    rw [hj 0 (by decide), hvl]; exact hK
  · show (BitVec.setWidth 32 (hdr'.getD 1 0#64 >>> 32)).toNat = p.nP
    rw [hj 1 (by decide)]; exact hNP
  · show (BitVec.setWidth 32 (hdr'.getD 2 0#64 >>> 32)).toNat = p.resSort
    rw [hj 2 (by decide)]; exact hRS
  · show (BitVec.setWidth 32 (hdr'.getD 3 0#64)).getLsbD 0 = p.large
    rw [hj 3 (by decide)]; exact hLg
  · rw [hj 4 (by decide), rmrel_lps hrel]; exact LpsIn.mono hsub hLps
  · intro i hi
    have hi' : i < p.members.length := by rw [← hvl]; exact hi
    have hik : i < p.k := hi'
    have hv : ({ p with members := v } : BlockShape).members[i] =
        { p.members[i] with cvT := { p.members[i].cvT with type := (v.getD i default).cvT.type } } := by
      have h1 := rmrel_getElem? hrel i hi'
      have h2 : v[i]? = some v[i] := List.getElem?_eq_getElem hi
      rw [h2] at h1
      exact Option.some.inj h1
    rw [hv]
    have hlen' : ((mw'.drop (5 * i)).take 5).length = 5 := by
      rw [List.length_take, List.length_drop]; omega
    refine ⟨(mw'.drop (5 * i)).take 5, ?_, ?_⟩
    · show InRO _ (hdr'.getD 6 0#64 + BitVec.ofNat 64 (40 * i)) _
      rw [h6, ← addr40]
      exact InRO.sub (InRO.cons _ (InRO.head R _ mw')) (5 * i) 5 (by omega)
    · show MsW _ b (hdr'.getD 7 0#64) ((mw'.drop (5 * i)).take 5) _
      rw [hj 7 (by decide)]
      obtain ⟨hlo0, hhi0⟩ := hlo i hik
      obtain ⟨-, hname, -, hdecl, hnidx, hnc, hlps, hcs⟩ := ms_words hS hIm hml hc i hi'
      have e0 : ((mw'.drop (5 * i)).take 5).getD 0 0#64 = mw'.getD (5 * i) 0#64 := by
        rw [getD_take_drop5 _ _ _ _ (by decide), Nat.add_zero]
      have e1 : ((mw'.drop (5 * i)).take 5).getD 1 0#64 = mw.getD (5 * i + 1) 0#64 := by
        rw [getD_take_drop5 _ _ _ _ (by decide)]; exact hjm _ (by omega)
      have e2 : ((mw'.drop (5 * i)).take 5).getD 2 0#64 = mw.getD (5 * i + 2) 0#64 := by
        rw [getD_take_drop5 _ _ _ _ (by decide)]; exact hjm _ (by omega)
      have e3 : ((mw'.drop (5 * i)).take 5).getD 3 0#64 = mw.getD (5 * i + 3) 0#64 := by
        rw [getD_take_drop5 _ _ _ _ (by decide)]; exact hjm _ (by omega)
      have o0 : ((mw.drop (5 * i)).take 5).getD 0 0#64 = mw.getD (5 * i) 0#64 := by
        rw [getD_take_drop5 _ _ _ _ (by decide), Nat.add_zero]
      have o1 : ((mw.drop (5 * i)).take 5).getD 1 0#64 = mw.getD (5 * i + 1) 0#64 :=
        getD_take_drop5 _ _ _ _ (by decide)
      have o2 : ((mw.drop (5 * i)).take 5).getD 2 0#64 = mw.getD (5 * i + 2) 0#64 :=
        getD_take_drop5 _ _ _ _ (by decide)
      have o3 : ((mw.drop (5 * i)).take 5).getD 3 0#64 = mw.getD (5 * i + 3) 0#64 :=
        getD_take_drop5 _ _ _ _ (by decide)
      simp only [lo32, hi32] at hlo0 hhi0 hname hdecl hnidx hnc hcs
      rw [o0] at hname
      rw [o1] at hdecl hnidx
      rw [o2] at hnc hcs
      rw [o3] at hlps
      refine ⟨hlen', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 32 (((mw'.drop (5 * i)).take 5).getD 0 0#64)).toNat = p.members[i].cvT.name
        rw [e0, hlo0]; exact hname
      · show (BitVec.setWidth 32 (((mw'.drop (5 * i)).take 5).getD 0 0#64 >>> 32)).toNat =
          (v.getD i default).cvT.type
        rw [e0]; exact hhi0
      · show (BitVec.setWidth 32 (((mw'.drop (5 * i)).take 5).getD 1 0#64)).toNat = p.members[i].declared.type
        rw [e1]; exact hdecl
      · show (BitVec.setWidth 32 (((mw'.drop (5 * i)).take 5).getD 1 0#64 >>> 32)).toNat = p.members[i].nIdx
        rw [e1]; exact hnidx
      · show (BitVec.setWidth 32 (((mw'.drop (5 * i)).take 5).getD 2 0#64 >>> 32)).toNat =
          p.members[i].ctors.length
        rw [e2]; exact hnc
      · show b.LpsL (((mw'.drop (5 * i)).take 5).getD 3 0#64) p.members[i].cvT.lps
        rw [e3]; exact hlps
      · intro j hjl
        show G2.CsIn _ b (hdr.getD 7 0#64 +
          BitVec.ofNat 64 (24 * (BitVec.setWidth 32 (((mw'.drop (5 * i)).take 5).getD 2 0#64)).toNat) +
          BitVec.ofNat 64 (24 * j)) (p.members[i].ctors[j]'hjl)
        rw [e2]
        exact CsIn.mono hsub (hcs j hjl)

theorem shFlags_transfer {p : BlockShape} {hdr hdr' : List (BitVec 64)} {v : List MemberShape}
    (h : ShFlags p hdr) (hj : ∀ j, j ≠ 6 → hdr'.getD j 0#64 = hdr.getD j 0#64) :
    ShFlags { p with members := v } hdr' := by
  show (BitVec.setWidth 32 (hdr'.getD 3 0#64)).getLsbD 2 = p.flags.isSome
  rw [hj 3 (by decide)]; exact h

theorem shapeLive_transfer {st : Store} {p : BlockShape} {v : List MemberShape} (h : G2.ShapeLive st p)
    (hrel : RMRel p.members v) (hty : ∀ ms ∈ v, LiveE st ms.cvT.type) :
    G2.ShapeLive st { p with members := v } := by
  obtain ⟨hm, hrs, hl⟩ := h
  refine ⟨?_, hrs, ?_⟩
  · intro ms hms
    obtain ⟨m, hm', he⟩ := rmrel_mem hrel hms
    obtain ⟨⟨⟨hn, -⟩, hnm, hlp⟩, hd, hc⟩ := hm m hm'
    have e1 : ms.cvT.name = m.cvT.name := congrArg (fun x => x.cvT.name) he
    have e2 : ms.cvT.lps = m.cvT.lps := congrArg (fun x => x.cvT.lps) he
    have e3 : ms.declared = m.declared := congrArg (fun x => x.declared) he
    have e4 : ms.ctors = m.ctors := congrArg (fun x => x.ctors) he
    refine ⟨⟨⟨?_, hty ms hms⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [e1]; exact hn
    · rw [e1]; exact hnm
    · rw [e2]; exact hlp
    · rw [e3]; exact hd
    · rw [e4]; exact hc
  · rw [rmrel_lps hrel]; exact hl

theorem declAgree_transfer {p : BlockShape} {v : List MemberShape} (h : DeclAgree p) (hrel : RMRel p.members v) :
    DeclAgree { p with members := v } := by
  intro ms hms
  obtain ⟨m, hm', he⟩ := rmrel_mem hrel hms
  have e1 : ms.cvT.name = m.cvT.name := congrArg (fun x => x.cvT.name) he
  have e2 : ms.cvT.levelParams = m.cvT.levelParams := congrArg (fun x => x.cvT.lps) he
  have e3 : ms.declared = m.declared := congrArg (fun x => x.declared) he
  rw [e1, e2, e3]
  exact h m hm'

theorem names_transfer {st st' : Store} {p : BlockShape} {v : List MemberShape}
    (h : ∀ ms ∈ p.members, ∃ w, st.node? ms.cvT.name = some (.n w))
    (hx : st.Ext st') (hrel : RMRel p.members v) : ∀ ms ∈ v, ∃ w, st'.node? ms.cvT.name = some (.n w) := by
  intro ms hms
  obtain ⟨m, hm', he⟩ := rmrel_mem hrel hms
  have e1 : ms.cvT.name = m.cvT.name := congrArg (fun x => x.cvT.name) he
  obtain ⟨w, hw⟩ := h m hm'
  refine ⟨w, ?_⟩
  rw [e1]
  unfold Store.node? at hw ⊢
  cases hn : st.nodes[m.cvT.name]? with
  | none => rw [hn] at hw; simp at hw
  | some ent => rw [hn] at hw; rw [hx.nodes _ ent hn]; exact hw

end ConLecheX86.Prove.F11.Drv.CheckBlock
