"""Refresh the versioned primary sources and public citation list, writing to stdout."""
import hashlib
import json
from html.parser import HTMLParser
from urllib.request import Request, urlopen

PAPERS = (
    '2606.08621v1', '2606.08621v2', '2609.18152v1', '2606.12187v2',
    '2607.20196v1', '2608.14499v2', '2608.16019v1', '2609.05132v1',
    '2609.19394v2', '2610.36613v1',
)


def fetch(url):
    request = Request(url, headers={'User-Agent': 'Facility-location literature audit/1.0'})
    with urlopen(request, timeout=30) as response:
        return response.read()


class Title(HTMLParser):
    def __init__(self):
        super().__init__()
        self.inside = False
        self.parts = []

    def handle_starttag(self, tag, attrs):
        if tag == 'title':
            self.inside = True

    def handle_endtag(self, tag):
        if tag == 'title':
            self.inside = False

    def handle_data(self, data):
        if self.inside:
            self.parts.append(data)


if __name__ == '__main__':
    for paper in PAPERS:
        url = 'https://arxiv.org/html/' + paper
        body = fetch(url)
        title = Title()
        title.feed(body.decode('utf-8'))
        print(url, hashlib.sha256(body).hexdigest(), ' '.join(''.join(title.parts).split()))
    url = ('https://api.openalex.org/works?filter=cites:W7163985782,'
           'to_publication_date:2026-12-07&per_page=100')
    records = json.loads(fetch(url))
    print('OpenAlex citing works through 2026-12-07 (live index):', records['meta']['count'])
    for work in sorted(records['results'], key=lambda w: (w['publication_date'], w['id'])):
        print(work['publication_date'], work['doi'], work['title'])
