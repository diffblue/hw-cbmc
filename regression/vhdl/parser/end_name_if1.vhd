-- IEEE 1076-2008 10.8: the label after "end if" shall repeat the
-- label of the if statement
entity end_name_if1 is port(a : in bit; o : out bit); end;
architecture rtl of end_name_if1 is
begin
  process(a)
  begin
    l1: if a = '1' then
      o <= '1';
    end if wrong;
  end process;
end;
