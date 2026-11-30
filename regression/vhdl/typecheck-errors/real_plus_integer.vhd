-- IEEE 1076-2008 9.2.6: the operands of + have the same type; an
-- integer literal is not converted to real
entity real_plus_integer is
  port(r : in real; y : out real);
end;
architecture rtl of real_plus_integer is
begin
  y <= r + 1;
end;
