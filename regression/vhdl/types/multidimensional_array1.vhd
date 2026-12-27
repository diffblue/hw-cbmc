-- IEEE 1076-2008 5.3.2: a two-dimensional array type
entity multidimensional_array1 is
  port(y : out bit);
end;
architecture rtl of multidimensional_array1 is
  type matrix is array (0 to 1, 0 to 2) of bit;
  constant m : matrix := (('1', '0', '1'), ('0', '1', '0'));
begin
  y <= m(1, 1);
  p1: assert m(0, 0) = '1' and m(0, 1) = '0';
  p2: assert y = '1';
end;
