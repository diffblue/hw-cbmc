-- IEEE 1076-2008 10.10: "If a label appears at the end of a loop
-- statement, it shall repeat the loop label."
entity end_name_loop is
  port(a : in bit_vector(3 downto 0); o : out bit);
end;
architecture rtl of end_name_loop is
begin
  process(a)
    variable v : bit;
  begin
    v := '0';
    l1: for i in 0 to 3 loop
      v := v or a(i);
    end loop l2; -- illegal: does not repeat l1
    o <= v;
  end process;
end;
