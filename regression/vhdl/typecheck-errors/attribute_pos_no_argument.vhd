-- IEEE 1076-2008 16.2.2: T'pos is a function attribute, and takes
-- an argument
entity attribute_pos_no_argument is
end;
architecture rtl of attribute_pos_no_argument is
  type color is (red, green, blue, yellow);
begin
  p1: assert color'pos = 1;
end;
