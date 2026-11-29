-- IEEE 1076-2008 15.4.3: extended identifiers are case sensitive, so
-- the end label \P\ does not repeat the process label \p\
entity end_name_extended1 is port(a : in bit; o : out bit); end;
architecture rtl of end_name_extended1 is
begin
  \p\: process(a)
  begin
    o <= a;
  end process \P\;
end;
