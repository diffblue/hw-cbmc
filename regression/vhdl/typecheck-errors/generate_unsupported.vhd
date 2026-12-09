-- IEEE 1076-2008 11.8: generate statements are parsed, including the
-- VHDL-2008 forms, but not elaborated yet
entity generate_unsupported is
  port(a : in bit_vector(1 downto 0); y : out bit_vector(1 downto 0));
end;
architecture rtl of generate_unsupported is
begin
  gen: for i in 0 to 1 generate
    y(i) <= not a(i);
  end generate;
end;
