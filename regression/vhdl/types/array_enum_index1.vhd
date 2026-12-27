-- IEEE 1076-2008 5.3.2.1: an array indexed by an enumeration type
entity array_enum_index1 is
  port(y : out bit);
end;
architecture rtl of array_enum_index1 is
  type color is (red, green, blue);
  type flags is array (color) of bit;
  constant f : flags := (red => '1', green => '0', blue => '1');
begin
  y <= f(blue);
  p1: assert f(red) = '1' and f(green) = '0';
  p2: assert y = '1';
end;
