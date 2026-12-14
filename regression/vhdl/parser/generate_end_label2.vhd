-- IEEE 1076-2008 11.8: the body of a for generate statement has no
-- alternative label, so there is none to repeat at its end
entity generate_end_label2 is end;
architecture rtl of generate_end_label2 is
  signal y : bit_vector(1 downto 0);
begin
  g1: for i in 0 to 1 generate
    y(i) <= '1';
  end g1;
  end generate;
end;
