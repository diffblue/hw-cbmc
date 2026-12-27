-- IEEE 1076-2008 5.3.2.2: the index range of an array value must lie
-- within the index subtype of the type; a literal of an unconstrained
-- type is too long when it does not fit
entity index_range_literal is
end;
architecture rtl of index_range_literal is
  subtype idx is integer range 1 to 3;
  type t is array (idx range <>) of bit;
  constant c : t := "10101";
begin
end;
