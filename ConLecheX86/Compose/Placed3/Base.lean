namespace ConLecheX86.Compose.Placed3

theorem inf_l {α : Type} {a b c : List α} (h : a <:+: b) : a <:+: List.append b c :=
  h.trans (List.prefix_append b c).isInfix

theorem inf_r {α : Type} {a b c : List α} (h : a <:+: c) : a <:+: List.append b c :=
  h.trans (List.suffix_append b c).isInfix

end ConLecheX86.Compose.Placed3
