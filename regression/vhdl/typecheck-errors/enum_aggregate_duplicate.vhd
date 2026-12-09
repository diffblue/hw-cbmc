-- IEEE 1076-2008 9.3.3.3: each element of an array aggregate is given
-- exactly once
entity enum_aggregate_duplicate is
  port(y : out bit);
end;
architecture rtl of enum_aggregate_duplicate is
  type color is (red, green, blue);
  type flags is array (color) of bit;
  constant f : flags := (red => '1', red to green => '0', blue => '1');
begin
  y <= f(red);
end;
