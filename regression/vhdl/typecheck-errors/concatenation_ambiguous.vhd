-- IEEE 1076-2008 9.2.5, 12.5: with two visible array types with the
-- element type colour, "c & d" is ambiguous unless the context resolves
-- the overloading, which is not supported yet.
entity concatenation_ambiguous is
  port(o : out bit);
end;
architecture rtl of concatenation_ambiguous is
  type colour is (red, green, blue);
  type colour_vector is array (natural range <>) of colour;
  type colour_pair is array (1 to 2) of colour;
  signal c, d : colour;
  signal cv : colour_vector(0 to 1);
begin
  cv <= c & d; -- ambiguous: colour_vector or colour_pair
  o <= '1';
end;
