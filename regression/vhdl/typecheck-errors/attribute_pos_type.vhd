-- IEEE 1076-2008 16.2.2: the argument of T'pos is of the base type
-- of T
entity attribute_pos_type is
end;
architecture rtl of attribute_pos_type is
  signal b : boolean := true;
begin
  p1: assert integer'pos(b) = 1;
end;
