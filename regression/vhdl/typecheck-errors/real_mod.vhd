-- IEEE 1076-2008 9.2.7: mod and rem are predefined for integer types
-- only
entity real_mod is
  port(r : in real; y : out real);
end;
architecture rtl of real_mod is
begin
  y <= r mod 2.0;
end;
