-- IEEE 1076-2008 16.2.2: T'succ(X) is an error if X is the last value
-- of the base type of T
entity attribute_succ_last is
end;
architecture rtl of attribute_succ_last is
  type color is (red, green, blue, yellow);
begin
  p1: assert color'succ(yellow) = red;
end;
