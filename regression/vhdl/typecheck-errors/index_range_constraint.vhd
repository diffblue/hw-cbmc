-- IEEE 1076-2008 5.3.2.2: an index constraint must lie within the
-- index subtype of the array type
entity index_range_constraint is
end;
architecture rtl of index_range_constraint is
  subtype idx is integer range 1 to 3;
  type t is array (idx range <>) of bit;
  signal s : t(0 to 2);
begin
end;
