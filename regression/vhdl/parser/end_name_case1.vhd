-- IEEE 1076-2008 10.9: the label after "end case" shall repeat the
-- label of the case statement
entity end_name_case1 is port(a : in bit; o : out bit); end;
architecture rtl of end_name_case1 is
begin
  process(a)
  begin
    l1: case a is
      when '1' => o <= '1';
      when others => o <= '0';
    end case L2;
  end process;
end;
