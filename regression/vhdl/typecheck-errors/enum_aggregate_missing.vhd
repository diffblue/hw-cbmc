-- IEEE 1076-2008 9.3.3.3: an array aggregate gives a value for every
-- element of the array
entity enum_aggregate_missing is
  port(y : out bit);
end;
architecture rtl of enum_aggregate_missing is
  type color is (red, green, blue);
  type flags is array (color) of bit;
  constant f : flags := (red => '1', blue => '0');
begin
  y <= f(red);
end;
