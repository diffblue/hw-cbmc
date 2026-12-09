-- IEEE 1164: to_X01 is declared in std_logic_1164, which must be
-- made visible by a use clause
entity to_x01_package is
  port(a : in bit; y : out bit);
end;
architecture rtl of to_x01_package is
begin
  y <= to_X01(a);
end;
