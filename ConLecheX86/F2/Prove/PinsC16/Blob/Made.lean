import ConLecheX86.F2.Prove.PinsC16.Blob.Num

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Blob
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK StoreOK TabDec WGeo
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

open ConLecheX86.F2.Compose.Bridge (FreshFrom)

variable [XHost]

/-- **What a maker's post gives** for the whole store. -/
theorem made_facts (K : BlobShort.Kind) {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {anonH lzH h1 h2 h : Handle} {e : Env} {B S : BitVec 64}
    (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e) (hacc : WholeAcc2 B S w) (hd1 : (st.decodeE h1).isSome = true) (hd2 : (st.decodeE h2).isSome = true)
    (hmk : K.mk st h1 h2 = some (h, st')) (hok' : StoreImgOK2 st' img') (hgr : Grow2 w.img img') :
    WholeNext st st' w { w with img := img' } anonH lzH e B S ∧ h < 2 ^ 32 ∧ (st'.decodeE h).isSome = true ∧ FreshFrom st st' img' ∧ WGeo w { w with img := img' } ∧
      (ConLecheX86.Model.Store.PadsOK2 st w.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) := by
  have hwf := hok.1.wf
  obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.mp hd1
  obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.mp hd2
  cases K
  · have hspec := ConLecheX86.Link.mkApp2_spec hwf he1 he2 hmk
    have hdec : (st'.decodeE h).isSome = true := by rw [hspec.2.2]; rfl
    exact ⟨whole_of_mkApp hok henv hacc hmk hok' hgr, (MkApp.kid_facts2 hok' hdec).2.2, hdec,
      ConLecheX86.F2.Prove.Pins.fresh_of_intern0 (v := .e (.app h1 h2)) hok.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl, ConLecheX86.F2.Prove.Pins.WGeo.img w img',
      fun hz => ConLecheX86.Model.Store.PadsOK2.hot_ok (v := .e (.app h1 h2)) hok.1.img rfl (fun _ h => by cases h) hmk hgr hz⟩
  · have hspec := ConLecheX86.Link.mkLam2_spec hwf he1 he2 hmk
    have hdec : (st'.decodeE h).isSome = true := by rw [hspec.2.2]; rfl
    exact ⟨whole_of_mkLam hok henv hacc hmk hok' hgr, (MkApp.kid_facts2 hok' hdec).2.2, hdec,
      ConLecheX86.F2.Prove.Pins.fresh_of_intern0 (v := .e (.lam h1 h2)) hok.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl, ConLecheX86.F2.Prove.Pins.WGeo.img w img',
      fun hz => ConLecheX86.Model.Store.PadsOK2.hot_ok (v := .e (.lam h1 h2)) hok.1.img rfl (fun _ h => by cases h) hmk hgr hz⟩
  · have hspec := ConLecheX86.Link.mkForallE2_spec hwf he1 he2 hmk
    have hdec : (st'.decodeE h).isSome = true := by rw [hspec.2.2]; rfl
    exact ⟨whole_of_mkPi hok henv hacc hmk hok' hgr, (MkApp.kid_facts2 hok' hdec).2.2, hdec,
      ConLecheX86.F2.Prove.Pins.fresh_of_intern0 (v := .e (.forallE h1 h2)) hok.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl, ConLecheX86.F2.Prove.Pins.WGeo.img w img',
      fun hz => ConLecheX86.Model.Store.PadsOK2.hot_ok (v := .e (.forallE h1 h2)) hok.1.img rfl (fun _ h => by cases h) hmk hgr hz⟩

/-- The second number of a short line: it names an expression, `]` stands behind it. -/
structure Snd (x : BlobArgs) (g : LG) (K : BlobShort.Kind) (k1 k2 u2 : Nat) (h2 : Handle) : Prop where
  num : BlobShort.Num ((win x).drop (g.c + K.len + k1 + 1)) k2 u2
  lt : u2 < g.tab.size
  slot : g.tab[u2] = .e h2
  close : (win x)[g.c + K.len + k1 + 1 + k2]? = some 0x5D#8

/-- **The facts of the cut `made`.** -/
theorem made_pre {G : Nat} {x : BlobArgs} {t s s' : MachineData} {K : BlobShort.Kind} {g : LG} {k1 u1 k2 u2 : Nat} {h1 h2 h : Handle} {st' : Store} {img' : StoreImg2}
    (hin : InP G x t g s) (hb : Beg x g K) (h1' : Fst x g K k1 u1 h1 s) (h2' : Snd x g K k1 k2 u2 h2) (hmk : K.mk g.st h1 h2 = some (h, st')) (hok' : StoreImgOK2 st' img')
    (hgr : Grow2 g.w.img img') (e1 : s'.regs.rsp = s.regs.rsp) (e2 : s'.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 (g.c + BlobShort.total K k1 k2))
    (e3 : s'.regs.rbp = s.regs.rbp) (e4 : s'.regs.r12 = s.regs.r12) (e5 : s'.regs.r13 = s.regs.r13) (e6 : s'.regs.r14 = s.regs.r14) (e7 : s'.regs.r15 = s.regs.r15)
    (e8 : s'.df = false) (e9 : Kept s s') (e10 : BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.ofNat 32 h) :
    ClosePre G x t g.R g.c (BlobShort.total K k1 k2) g.st st' { g.w with img := img' } g.e g.tab (.e h) (K.ent (.idx u1) (.idx u2)) g.pre g.tab.size g.tab s' ∧
      TabDec st' (g.tab.push (.e h)) ∧ g.tab.size < 131072 ∧ h < 2 ^ 32 ∧ BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.ofNat 32 h := by
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrG, hwG, hrF, hwF, hbp, h12, h13, hbx, hend, hrL, hrlit, hstore, hsenv,
    heok, hkb, hwg, hwacc, heacc, htmp, htd, hepre, hhdr, hR, hlines, hcm, hext, hfr, hgeo, hpads⟩, hlt⟩ := hin
  have hd1 : (g.st.decodeE h1).isSome = true := htd.eDec (BlobShort.getEH_idx h1'.lt h1'.slot)
  have hd2 : (g.st.decodeE h2).isSome = true := htd.eDec (BlobShort.getEH_idx h2'.lt h2'.slot)
  obtain ⟨hW, h32, hdec, hfresh, hgeo', hpads'⟩ := made_facts K hstore hsenv hwacc hd1 hd2 hmk hok' hgr
  obtain ⟨r1, r2, r3⟩ := BlobShort.short_reads K (L := (win x).drop g.c) hb (by rw [List.drop_drop]; exact h1'.num) (by rw [List.getElem?_drop, ← Nat.add_assoc]; exact h1'.comma)
    (by rw [List.drop_drop]; have := h2'.num; rwa [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc K.len] at this)
    (by rw [List.getElem?_drop]; have := h2'.close; rwa [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc K.len, ← Nat.add_assoc (K.len + k1)] at this)
  have hstep := BlobShort.short_step K (anonH := x.anonH) (lzH := x.lzH) h1'.lt h1'.slot h2'.lt h2'.slot hmk
  have hcn := le_m_of_noLF (win_lf hend) hcm r2
  refine ⟨?_, ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin.TabDec.pushE (htd.ext hW.2.2.2.2) hdec, hlt, h32, e10⟩
  unfold ClosePre
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact ⟨hsp, hal, h14, h15, rfl, kept_trans hkept e9, hrG, hwG, hrF, hwF, hbp, h12, h13, rfl, hend, hrL, hrlit, hW.1, hW.2.1, heok, hkb, hwg.trans hW.2.2.1, hW.2.2.2.1, heacc, htmp, hepre,
    r3, r2, hstep, hhdr, hR, hlines, hcn, hext.trans hW.2.2.2.2, fresh_transW hfr hstore hW.2.2.2.2 hW.2.2.1 hfresh, hgeo.trans hgeo', fun hz => hpads' (hpads hz)⟩

end ConLecheX86.F2.Prove.PinsC16.Blob
