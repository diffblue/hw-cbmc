-- IEEE 1076-2008 11.8: the label after "end generate" shall repeat the
-- label of the generate statement
entity end_name_generate1 is port(a : in bit_vector(1 downto 0); o : out bit_vector(1 downto 0)); end;
architecture rtl of end_name_generate1 is
begin
  g0: for i in 0 to 1 generate
    o(i) <= a(i);
  end generate g1;
end;
