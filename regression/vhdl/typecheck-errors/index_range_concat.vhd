-- IEEE 1076-2008 9.2.5: the result of a concatenation has an index
-- range starting at the left bound of the index subtype; it is an
-- error when that range does not lie within the index subtype
entity index_range_concat is
end;
architecture rtl of index_range_concat is
  subtype idx is integer range 1 to 3;
  type t is array (idx range <>) of bit;
  constant a : t(1 to 2) := "10";
  constant c : t := a & a;
begin
end;
