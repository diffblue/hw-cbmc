-- IEEE 1076-2008 16.2.2: the argument of T'val must be the position
-- number of a value of the base type of T
entity attribute_val_range is
end;
architecture rtl of attribute_val_range is
  type color is (red, green, blue, yellow);
begin
  p1: assert color'val(9) = red;
end;
